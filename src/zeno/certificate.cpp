#include <zeno/certificate.hpp>

#include <zeno/flights.hpp>
#include <zeno/forest.hpp>
#include <zeno/no_handover.hpp>
#include <zeno/ns.hpp>
#include <zeno/ns_search.hpp>
#include <zeno/roles.hpp>
#include <zeno/one_plane.hpp>
#include <zeno/parallel.hpp>
#include <zeno/reduce.hpp>

#include <algorithm>
#include <istream>
#include <numeric>
#include <optional>
#include <ostream>
#include <sstream>
#include <stdexcept>

namespace zeno
{
namespace
{
std::size_t at(int v) { return static_cast<std::size_t>(v); }

/// Lower bounds at the levels of an instance, sharing tables that cover every
/// level below a point of makespan <= maxMakespan. A plan of makespan M <
/// nextMakespan has every load within level(nextMakespan) (in level units).
class LevelBounds
{
public:
    LevelBounds(const Instance& instance, Time maxMakespan)
        : instance_(instance)
        , r(reduce(instance))
        , maxLevel_(std::max<Time>(level(maxMakespan), 0))
        , low_(r.low, r.c, r.maxGroup(), maxLevel_)
        , fill_(r.fill, r.c, r.maxGroup(), maxLevel_)
        , roles_(r, maxLevel_) {}
    LevelBounds(const LevelBounds&) = delete;
    LevelBounds& operator=(const LevelBounds&) = delete;

    [[nodiscard]] Time level(Time nextMakespan) const { return (nextMakespan - 1) / r.makespanPerLevel; }

    Cost relaxed(Time T) const { return T < 0 ? kInfCost : relaxedCost(r, low_, checked(T)); }
    Cost forest(Time T) const { return T < 0 ? kInfCost : forestCost(r, fill_, checked(T), r.maxTree()); }
    Cost roles(Time T) const { return T < 0 ? kInfCost : roles_.bound(checked(T)); }
    /// Multipliers per original city.
    Cost lagrangian(Time T, const std::vector<Cost>& original) const
    {
        if(T < 0)
            return kInfCost;
        std::vector<Cost> mu;
        for(int i : r.original)
            mu.push_back(original[at(i)]);
        return lagrangianValue(r, checked(T), mu);
    }
    /// The exact balanced bound, or nothing when the program gives up. It runs
    /// the program's fast path, as the solver does by default (switch role-dp):
    /// with the original path's limits it would give up on gaps the solver
    /// closed. The Lean checker recomputes the bound independently.
    std::optional<Cost> balanced(Time T, Cost target) const
    {
        if(T < 0)
            return kInfCost;
        const auto remaining = remainingPlanesBound(r, roles_, checked(T));
        const BalancedRoles program(r, fill_, T, 2'000'000, 50'000'000, target, &remaining, true);
        if(!program.complete())
            return std::nullopt;
        return program.value();
    }

    /// The exhaustive search closes the region: no configuration of cost <
    /// costBelow finishes before makespanBelow. Nothing when it gives up.
    std::optional<bool> search(Time T, Cost costBelow, Time makespanBelow) const
    {
        if(T < 0)
            return true;
        const GapSearch g = searchGap(instance_, r, fill_, roles_, checked(T), costBelow, makespanBelow);
        if(g.outcome == GapSearch::Outcome::Incomplete)
            return std::nullopt;
        return g.outcome == GapSearch::Outcome::Closed;
    }

    const Instance& instance_;
    const ReducedInstance r;

private:
    Time checked(Time T) const
    {
        if(T > maxLevel_)
            throw std::logic_error("LevelBounds: level outside the table");
        return T;
    }
    Time maxLevel_;
    OnePlaneTable low_, fill_;
    RoleRelaxation roles_;
};

const char* kindName(GapBound kind)
{
    switch(kind)
    {
        case GapBound::Relaxed: return "relaxed";
        case GapBound::Forest: return "forest";
        case GapBound::Roles: return "roles";
        case GapBound::Lagrangian: return "lagrangian";
        case GapBound::Balanced: return "balanced";
        case GapBound::Search: return "search";
        case GapBound::Closed: return "closed";
        case GapBound::Work: return "work";
        case GapBound::Price: return "price";
        case GapBound::PriceCentral: return "price-central";
        case GapBound::Split: return "split";
        case GapBound::Odd: return "odd";
    }
    return "?";
}

std::optional<GapBound> kindFromName(const std::string& name)
{
    for(GapBound k : {GapBound::Relaxed, GapBound::Forest, GapBound::Roles, GapBound::Lagrangian, GapBound::Balanced, GapBound::Search, GapBound::Closed,
                      GapBound::Work, GapBound::Price, GapBound::PriceCentral, GapBound::Split, GapBound::Odd})
        if(name == kindName(k))
            return k;
    return std::nullopt;
}

/// Tokenised lines without comments or blank lines, with their numbers.
class Lines
{
public:
    explicit Lines(std::istream& in)
    {
        int number = 0;
        for(std::string line; std::getline(in, line);)
        {
            ++number;
            std::istringstream words(line);
            std::vector<std::string> tokens;
            for(std::string w; words >> w;)
                tokens.push_back(w);
            if(tokens.empty() || tokens.front().starts_with('#'))
                continue;
            lines_.push_back({number, std::move(tokens)});
        }
    }

    const std::vector<std::string>& next(const std::string& keyword, std::size_t arity)
    {
        if(pos_ >= lines_.size())
            throw std::runtime_error("certificate: unexpected end of file, expected '" + keyword + "'");
        const auto& [number, tokens] = lines_[pos_++];
        line_ = number;
        if(!keyword.empty() && tokens.front() != keyword)
            fail("expected '" + keyword + "', found '" + tokens.front() + "'");
        if(arity != kAny && tokens.size() != arity)
            fail("expected " + std::to_string(arity) + " tokens");
        return tokens;
    }

    [[noreturn]] void fail(const std::string& why) const
    {
        throw std::runtime_error("certificate, line " + std::to_string(line_) + ": " + why);
    }

    /// Whether the next line starts with `keyword`; nothing is consumed.
    [[nodiscard]] bool peek(const std::string& keyword) const
    {
        return pos_ < lines_.size() && lines_[pos_].second.front() == keyword;
    }

    std::int64_t number(const std::string& token) const
    {
        // Decimal digits only: std::stoll alone would also read a leading '+',
        // which the Lean reader (Parse.number) rejects.
        const bool digits = !token.empty() && std::ranges::all_of(token, [](char ch) { return ch >= '0' && ch <= '9'; });
        std::size_t used = 0;
        long long v = -1;
        try
        {
            if(digits)
                v = std::stoll(token, &used);
        }
        catch(const std::exception&)
        {
            used = 0;
        }
        if(!digits || used != token.size() || v < 0)
            fail("expected a non-negative integer, found '" + token + "'");
        if(v > kMaxValue)
            fail("value " + token + " exceeds the limit 2^36 of this reader");
        return v;
    }

    std::int64_t signedNumber(const std::string& token) const
    {
        if(!token.empty() && token.front() == '-')
            return -number(token.substr(1));
        return number(token);
    }

    bool done() const { return pos_ >= lines_.size(); }

    static constexpr std::size_t kAny = static_cast<std::size_t>(-1);
    /// Limits of this reader: they keep every sum of the checker far from
    /// overflow (at most 10^7 legs of values below 2^36).
    static constexpr std::int64_t kMaxValue = std::int64_t{1} << 36;
    static constexpr std::int64_t kMaxCount = 100'000;
    static constexpr std::int64_t kMaxLegs = 10'000'000;

private:
    std::vector<std::pair<int, std::vector<std::string>>> lines_;
    std::size_t pos_ = 0;
    int line_ = 0;
};
} // namespace

std::vector<GapBound> symmetricGaps(const Instance& instance, const Front& front)
{
    std::vector<GapBound> gaps;
    if(front.size() < 2)
        return gaps;
    const LevelBounds bounds(instance, front.back().makespan);
    for(std::size_t i = 0; i + 1 < front.size(); ++i)
    {
        const Time T = bounds.level(front[i + 1].makespan);
        gaps.push_back(bounds.relaxed(T) >= front[i].cost ? GapBound::Relaxed : GapBound::Forest);
    }
    return gaps;
}

std::vector<SymmetricGapStats> symmetricGapStats(const Instance& instance, const Front& front, unsigned threads)
{
    if(!instance.symmetric())
        throw std::invalid_argument("symmetricGapStats: the instance is not symmetric");
    if(front.size() < 2)
        return {};
    // The table of LevelBounds::relaxed, the certificate's `relaxed` bound, alone.
    const ReducedInstance r = reduce(instance);
    const Time perLevel = r.makespanPerLevel;
    for(const FrontPoint& point : front)
        if(point.makespan % perLevel != 0)
            throw std::invalid_argument("symmetricGapStats: a front makespan is not a whole level");
    const OnePlaneTable low(r.low, r.c, r.maxGroup(), front.back().makespan / perLevel - 1);
    std::vector<SymmetricGapStats> gaps(front.size() - 1);
    parallelFor(gaps.size(), threads, [&](std::size_t i) {
        SymmetricGapStats& g = gaps[i];
        const Cost cost = front[i].cost;
        // L at a level of the gap. L <= E = cost there, so pruning at the cost
        // leaves the value exact (ForestTuning); the unpruned program is the
        // fallback should the front not be E's.
        const auto L = [&](Time T) {
            const Cost v = relaxedCost(r, low, T, nullptr, {cost, false});
            return v <= cost ? v : relaxedCost(r, low, T);
        };
        const Time first = front[i].makespan / perLevel;
        g.level = front[i + 1].makespan / perLevel - 1; // (M_{i+1} - 1) / 2g, as the certificate
        g.levels = g.level - first + 1;
        g.relaxation = L(g.level);
        // The same test as symmetricGaps.
        g.kind = g.relaxation >= cost ? GapBound::Relaxed : GapBound::Forest;
        if(g.kind == GapBound::Forest)
        {
            // L is non-increasing: the smallest level of the gap with L < cost.
            Time lo = first, hi = g.level;
            while(lo < hi)
            {
                const Time mid = lo + (hi - lo) / 2;
                if(L(mid) < cost)
                    hi = mid;
                else
                    lo = mid + 1;
            }
            g.levelsBelow = g.level - lo + 1;
        }
    });
    return gaps;
}

Certificate makeCertificate(const Instance& instance, const SolveResult& result)
{
    if(result.plans.size() != result.front.size())
        throw std::invalid_argument("makeCertificate: the result has no plans (SolveOptions::plans)");
    Certificate cert;
    cert.instance = instance;
    cert.front = result.front;
    cert.plans = result.plans;
    cert.gaps = symmetricGaps(instance, result.front);
    cert.assumptions = {"S"};
    if(std::ranges::find(cert.gaps, GapBound::Forest) != cert.gaps.end())
    {
        // Theorems 4.4 and 4.5, under the hub triangles that (A1) and (AΔ) imply. The
        // Lean checker reads the token "A1" for forest gaps, and its soundness
        // covers both (Cert.check_sound_A1, Cert.check_sound_ATri).
        if(!checkFlights(instance).exactSymmetric())
            throw std::invalid_argument("no certificate: some gaps need the forest bound, which needs central flights that satisfy (A1) or (AΔ) "
                                        "(Theorem 4.4), and these satisfy neither (Example 4.7)");
        cert.assumptions.push_back("A1");
    }
    return cert;
}

Certificate makeBracketCertificate(const Instance& instance, const BracketResult& result)
{
    if(!result.exact())
        throw std::invalid_argument("the front is not exact: some gaps are open, so there is no certificate");
    if(result.plans.size() != result.upper.size())
        throw std::invalid_argument("makeBracketCertificate: the result has no plans (SolveOptions::plans)");
    Certificate cert;
    cert.version = 2;
    cert.instance = instance;
    cert.front = result.upper;
    cert.plans = result.plans;
    // The central flights the plans fly, if any, and those that the price
    // bounds verified on listed flights rely on: the certificate lists them.
    cert.central = centralFlightsOf(instance, cert.plans);
    if(result.usesPriceCentral())
    {
        for(const CentralEntry& e : result.priceCentral)
            if(std::ranges::find(cert.central, e) == cert.central.end())
                cert.central.push_back(e);
        std::ranges::sort(cert.central);
    }
    if(result.onePlane())
    {
        // Corollary 5.18: one plane, under (H). The front is solveOnePlane's.
        if(!onePlaneRoute(instance))
            throw std::logic_error("makeBracketCertificate: a one-plane result for an instance off the one-plane route");
        cert.fastest = GapBound::Odd;
        cert.gaps.assign(result.gapProof.size(), GapBound::Odd);
        cert.multipliers.assign(result.gapProof.size(), {});
        cert.gapPrices.assign(result.gapProof.size(), {});
        cert.gapSplits.assign(result.gapProof.size(), {});
        if(instance.symmetric())
            cert.assumptions.push_back("S");
        cert.assumptions.push_back(kHubTrianglesCI);
        return cert;
    }
    const ReducedInstance r = reduce(instance);
    bool needsA1 = false;
    // The price bound (gaps certified by prices, or the fastest point) needs (T).
    bool needsT = false;
    const auto kind = [&](GapProof proof) {
        switch(proof)
        {
            case GapProof::Relaxed: return GapBound::Relaxed;
            case GapProof::Roles: needsA1 = true; return GapBound::Roles;
            case GapProof::Lagrangian: needsA1 = true; return GapBound::Lagrangian;
            case GapProof::Balanced: needsA1 = true; return GapBound::Balanced;
            case GapProof::Search: needsA1 = true; return GapBound::Search;
            case GapProof::Odd: throw std::logic_error("makeBracketCertificate: an odd bound outside a one-plane result");
            case GapProof::Open: break;
        }
        throw std::logic_error("makeBracketCertificate: open gap in an exact bracket");
    };
    for(std::size_t i = 0; i < result.gapProof.size(); ++i)
    {
        // The bracket searched prices only for the gaps that its other bounds
        // do not certify for these central flights.
        PriceProof prices;
        SplitProof split;
        if(i < result.gapPrice.size() && result.gapPrice[i])
        {
            cert.gaps.push_back(i < result.gapPriceCentral.size() && result.gapPriceCentral[i] ? GapBound::PriceCentral : GapBound::Price);
            prices = *result.gapPrice[i];
            needsT = true;
        }
        else if(result.bySplit(i))
        {
            // A tree of case splits (applySplits): verified on the least table that (T) allows.
            cert.gaps.push_back(GapBound::Split);
            split = *result.gapSplit[i];
            needsT = true;
        }
        else
            cert.gaps.push_back(kind(result.gapProof[i]));
        std::vector<Cost> mu;
        if(cert.gaps.back() == GapBound::Lagrangian)
        {
            mu.assign(at(instance.n()), 0);
            for(std::size_t k = 0; k < r.original.size(); ++k)
                mu[at(r.original[k])] = result.gapMultipliers[i][k];
        }
        cert.multipliers.push_back(std::move(mu));
        cert.gapPrices.push_back(std::move(prices));
        cert.gapSplits.push_back(std::move(split));
    }
    // The fastest point keeps the bound the bracket found when that bound
    // reaches it and holds for these flights (lemma R always does, the others
    // under schedulable domination). Otherwise the work bound certifies it, if
    // it reaches it: a checker recomputes that bound from min_i (d_i + dbar_i),
    // which is the shortest route between the hubs when the flights satisfy (T).
    // Prices (Proposition 3.8) certify it when neither does.
    const bool reached = result.fastestLower == result.upper.front().makespan;
    const bool relaxedFastest = reached && result.fastestProof == GapProof::Relaxed;
    const FlightAssumptions flights = needsA1 || needsT || !relaxedFastest ? checkFlights(instance) : FlightAssumptions{};
    if(relaxedFastest || (reached && flights.schedDominated()))
        cert.fastest = kind(result.fastestProof);
    else if(result.fastestByWork())
    {
        if(!flights.hubTriangles)
            throw std::invalid_argument("no certificate: the fastest point is certified by the work bound (Proposition 3.7) for the central flights of "
                                        "this instance, which a certificate does not hold, and they violate the hub triangles (T), under which a "
                                        "checker could recompute it");
        if(result.work.hubBound != result.upper.front().makespan)
            throw std::logic_error("makeBracketCertificate: under (T) the work bound is that of the hub durations");
        cert.fastest = GapBound::Work;
        needsT = true;
    }
    else if(result.fastestPrice)
    {
        cert.fastest = result.fastestPriceCentral ? GapBound::PriceCentral : GapBound::Price;
        cert.fastestPrice = *result.fastestPrice;
        needsT = true;
    }
    else
        cert.fastest = kind(result.fastestProof); // needs schedulable domination, which fails below
    if(needsT && !flights.hubTriangles)
        throw std::logic_error("makeBracketCertificate: prices were found for central flights that violate (T)");
    // The bounds other than lemma R and the work bound hold under (A1-NS)
    // (Theorem 5.3), and under the hub triangles (T) for aligned durations
    // (Theorem 5.12).
    if(needsA1 && !flights.schedDominated())
        throw std::invalid_argument(std::string("no certificate: some bounds need (A1-NS) (Corollary 5.4), which the central flights violate, or the hub "
                                                "triangles (T) and aligned durations (Theorem 5.12), and ") +
                                    (flights.hubTriangles ? "the durations are not aligned" : flights.alignment.aligned ? "the central flights violate (T)" : "the central flights violate (T) and the durations are not aligned"));
    if(instance.symmetric())
        cert.assumptions.push_back("S");
    if(needsA1)
        cert.assumptions.push_back(flights.a1ns ? "A1-NS" : kAlignedRoute);
    // "T+AL" states (T) as well.
    if(needsT && !(needsA1 && !flights.a1ns))
        cert.assumptions.push_back(kHubTriangles);
    return cert;
}

std::optional<std::string> noCertificateReason(const Instance& instance, const BracketResult& result)
{
    if(!result.exact())
        return std::nullopt;
    try
    {
        if(result.plans.size() == result.upper.size())
            (void)makeBracketCertificate(instance, result);
        else
        {
            BracketResult copy = result;
            copy.plans.assign(copy.upper.size(), Plan{});
            (void)makeBracketCertificate(instance, copy);
        }
    }
    catch(const std::invalid_argument& e)
    {
        return std::string(e.what());
    }
    return std::nullopt;
}

/// A tree of case splits, as tokens: `leaf <q> <m>` and m pairs `<city> <charge>`, `<k>` and k
/// triples `<from> <to> <price>`; or `branch <city> <k>` and the two cases. Cities 1..n.
void writeSplitTree(std::ostream& out, const SplitTree& node)
{
    if(node.leaf)
    {
        out << " leaf " << node.q << " " << node.charges.size();
        for(const auto& [city, charge] : node.charges)
            out << " " << city + 1 << " " << charge;
        out << " " << node.prices.size();
        for(const FlightPrice& f : node.prices)
            out << " " << f.from << " " << f.to << " " << f.price;
        return;
    }
    out << " branch " << node.city + 1 << " " << node.k;
    for(const SplitTree& child : node.children)
        writeSplitTree(out, child);
}

void writeCertificate(std::ostream& out, const Certificate& cert)
{
    const Instance& in = cert.instance;
    const auto row = [&](const char* name, const auto& values) {
        out << name;
        for(auto v : values)
            out << " " << v;
        out << "\n";
    };
    out << "zeno-certificate " << cert.version << "\n";
    out << "instance " << in.n() << " " << in.t << " " << in.p << "\n";
    row("d", in.d);
    row("dbar", in.dbar);
    row("c", in.c);
    if(!cert.central.empty())
    {
        out << "central " << cert.central.size() << "\n";
        for(const CentralEntry& e : cert.central)
            out << e.i + 1 << " " << e.j + 1 << " " << e.duration << "\n";
    }
    row("assume", cert.assumptions);
    out << "front " << cert.front.size() << "\n";
    for(const auto& point : cert.front)
        out << point.cost << " " << point.makespan << "\n";
    const auto prices = [&](const PriceProof& proof) {
        out << " " << proof.level << " " << proof.q << " " << proof.prices.size();
        for(const FlightPrice& f : proof.prices)
            out << " " << f.from << " " << f.to << " " << f.price;
    };
    if(cert.version >= 2)
    {
        out << "fastest " << kindName(cert.fastest);
        if(cert.fastest == GapBound::Price || cert.fastest == GapBound::PriceCentral)
            prices(cert.fastestPrice);
        out << "\n";
    }
    for(std::size_t i = 0; i < cert.plans.size(); ++i)
    {
        out << "plan " << i + 1 << " " << cert.plans[i].planes.size() << "\n";
        for(std::size_t k = 0; k < cert.plans[i].planes.size(); ++k)
        {
            const auto& legs = cert.plans[i].planes[k];
            out << "plane " << k + 1 << " " << legs.size() << "\n";
            for(const Leg& leg : legs)
                out << leg.from << " " << leg.to << " " << leg.depart << " " << leg.arrive << " " << leg.passenger + 1 << "\n";
        }
    }
    out << "lower-bounds " << cert.gaps.size() << "\n";
    for(std::size_t i = 0; i < cert.gaps.size(); ++i)
    {
        out << i + 1 << " " << kindName(cert.gaps[i]);
        if(cert.gaps[i] == GapBound::Lagrangian)
            for(Cost mu : cert.multipliers[i])
                out << " " << mu;
        if(cert.gaps[i] == GapBound::Price || cert.gaps[i] == GapBound::PriceCentral)
            prices(cert.gapPrices[i]);
        if(cert.gaps[i] == GapBound::Split)
        {
            out << " " << cert.gapSplits.at(i).level;
            writeSplitTree(out, cert.gapSplits.at(i).tree);
        }
        out << "\n";
    }
    out << "end\n";
}

/// A tree of case splits from tokens[pos], as writeSplitTree writes it; `pos` ends after it.
SplitTree readSplitTree(Lines& lines, const std::vector<std::string>& tokens, std::size_t& pos, std::int64_t n, int depth)
{
    const auto need = [&](std::size_t count) {
        if(tokens.size() - pos < count)
            lines.fail("a split bound ends too early");
    };
    if(depth > 4096)
        lines.fail("a split bound is too deep");
    need(1);
    SplitTree node;
    const std::string& head = tokens[pos++];
    if(head == "branch")
    {
        need(2);
        const auto city = lines.number(tokens[pos]);
        if(city < 1 || city > n)
            lines.fail("a branch names city " + std::to_string(city) + ", not one of 1.." + std::to_string(n));
        node.leaf = false;
        node.city = static_cast<int>(city - 1);
        node.k = lines.number(tokens[pos + 1]);
        pos += 2;
        node.children.push_back(readSplitTree(lines, tokens, pos, n, depth + 1));
        node.children.push_back(readSplitTree(lines, tokens, pos, n, depth + 1));
        return node;
    }
    if(head != "leaf")
        lines.fail("a split bound is made of 'leaf' and 'branch'");
    need(2);
    node.q = lines.number(tokens[pos]);
    const auto m = lines.number(tokens[pos + 1]);
    pos += 2;
    if(static_cast<std::uint64_t>(m) > (tokens.size() - pos) / 2)
        lines.fail("a split bound ends too early");
    std::vector<std::int64_t> cities;
    for(std::int64_t j = 0; j < m; ++j, pos += 2)
    {
        const auto city = lines.number(tokens[pos]);
        if(city < 1 || city > n)
            lines.fail("a charge names city " + std::to_string(city) + ", not one of 1.." + std::to_string(n));
        cities.push_back(city);
        node.charges.emplace_back(static_cast<int>(city - 1), lines.signedNumber(tokens[pos + 1]));
    }
    std::ranges::sort(cities);
    if(std::ranges::adjacent_find(cities) != cities.end())
        lines.fail("a city has two charges");
    need(1);
    const auto k = lines.number(tokens[pos++]);
    if(static_cast<std::uint64_t>(k) > (tokens.size() - pos) / 3)
        lines.fail("a split bound ends too early");
    const auto goal = n + 1;
    std::vector<std::pair<std::int64_t, std::int64_t>> seen;
    for(std::int64_t j = 0; j < k; ++j, pos += 3)
    {
        const auto from = lines.number(tokens[pos]), to = lines.number(tokens[pos + 1]), price = lines.number(tokens[pos + 2]);
        if(from > goal || to > goal)
            lines.fail("unknown location in a price");
        if((from == 0 || from == goal) && (to == 0 || to == goal))
            lines.fail("a price names " + std::to_string(from) + " " + std::to_string(to) + ", which is not a flight");
        seen.emplace_back(from, to);
        node.prices.push_back({static_cast<int>(from), static_cast<int>(to), price});
    }
    std::ranges::sort(seen);
    if(std::ranges::adjacent_find(seen) != seen.end())
        lines.fail("a flight has two prices");
    return node;
}

std::vector<SplitProof> readSplitProofs(std::istream& input, int n)
{
    Lines lines(input);
    std::vector<SplitProof> out;
    while(!lines.done())
    {
        const auto& tokens = lines.next("", Lines::kAny);
        if(tokens.size() < 2)
            lines.fail("a line of case splits lists '<level>' and a tree");
        SplitProof proof;
        proof.level = lines.number(tokens[0]);
        std::size_t pos = 1;
        proof.tree = readSplitTree(lines, tokens, pos, n, 0);
        if(pos != tokens.size())
            lines.fail("unexpected values after a tree of case splits");
        out.push_back(std::move(proof));
    }
    return out;
}

Certificate readCertificate(std::istream& input)
{
    Lines lines(input);
    Certificate cert;
    const auto& header = lines.next("zeno-certificate", 2);
    if(header[1] != "1" && header[1] != "2")
        lines.fail("unsupported version " + header[1]);
    cert.version = header[1] == "1" ? 1 : 2;
    const auto& head = lines.next("instance", 4);
    const auto n = lines.number(head[1]);
    const auto t = lines.number(head[2]);
    const auto p = lines.number(head[3]);
    if(n > Lines::kMaxCount || t > Lines::kMaxCount || p > Lines::kMaxCount)
        lines.fail("n, t and p are limited to 100000 by this reader");
    cert.instance.t = static_cast<int>(t);
    cert.instance.p = static_cast<int>(p);
    const auto vector = [&](const char* name) {
        const auto& tokens = lines.next(name, at(static_cast<int>(n)) + 1);
        std::vector<std::int64_t> v;
        for(std::size_t i = 1; i < tokens.size(); ++i)
            v.push_back(lines.number(tokens[i]));
        return v;
    };
    cert.instance.d = vector("d");
    cert.instance.dbar = vector("dbar");
    cert.instance.c = vector("c");
    // The optional block `central k` and its k >= 1 lines `i j duration`.
    if(lines.peek("central"))
    {
        const auto k = lines.number(lines.next("central", 2)[1]);
        if(cert.version < 2)
            lines.fail("a central block needs version 2");
        if(k == 0)
            lines.fail("a central block lists at least one flight");
        if(k > Lines::kMaxLegs)
            lines.fail("too many central flights");
        for(std::int64_t e = 0; e < k; ++e)
        {
            const auto& entry = lines.next("", 3);
            const auto i = lines.number(entry[0]), j = lines.number(entry[1]), duration = lines.number(entry[2]);
            for(const auto city : {i, j})
                if(city < 1 || city > n)
                    lines.fail("a central flight names city " + std::to_string(city) + ", not one of 1.." + std::to_string(n));
            cert.central.push_back({static_cast<int>(i) - 1, static_cast<int>(j) - 1, duration});
        }
    }
    const auto& assume = lines.next("assume", Lines::kAny);
    cert.assumptions.assign(assume.begin() + 1, assume.end());
    const auto r = lines.number(lines.next("front", 2)[1]);
    if(r > Lines::kMaxLegs)
        lines.fail("too many points");
    std::int64_t totalLegs = 0;
    for(std::int64_t i = 0; i < r; ++i)
    {
        const auto& point = lines.next("", 2);
        cert.front.push_back({lines.number(point[0]), lines.number(point[1])});
    }
    // `price <M> <q> <k>` and k triples `<from> <to> <price>` from tokens[start]:
    // locations 0..n+1, a flight (not two hubs), each flight at most once.
    const auto readPrices = [&](const std::vector<std::string>& tokens, std::size_t start) {
        PriceProof proof;
        if(tokens.size() < start + 3)
            lines.fail("a price bound lists '<level> <q> <k>' and k prices");
        proof.level = lines.number(tokens[start]);
        proof.q = lines.number(tokens[start + 1]);
        const auto k = lines.number(tokens[start + 2]);
        if(static_cast<std::uint64_t>(k) > (tokens.size() - start - 3) / 3 || tokens.size() != start + 3 + 3 * at(static_cast<int>(k)))
            lines.fail("a price bound lists '<level> <q> <k>' and k prices '<from> <to> <price>'");
        const auto goal = n + 1;
        std::vector<std::pair<std::int64_t, std::int64_t>> seen;
        for(std::size_t j = start + 3; j < tokens.size(); j += 3)
        {
            const auto from = lines.number(tokens[j]), to = lines.number(tokens[j + 1]), price = lines.number(tokens[j + 2]);
            if(from > goal || to > goal)
                lines.fail("unknown location in a price");
            if((from == 0 || from == goal) && (to == 0 || to == goal))
                lines.fail("a price names " + std::to_string(from) + " " + std::to_string(to) + ", which is not a flight");
            seen.emplace_back(from, to);
            proof.prices.push_back({static_cast<int>(from), static_cast<int>(to), price});
        }
        std::ranges::sort(seen);
        if(std::ranges::adjacent_find(seen) != seen.end())
            lines.fail("a flight has two prices");
        return proof;
    };
    if(cert.version >= 2)
    {
        const auto& fastest = lines.next("fastest", Lines::kAny);
        if(fastest.size() < 2)
            lines.fail("expected 2 tokens");
        const auto kind = kindFromName(fastest[1]);
        if(!kind || *kind == GapBound::Forest || *kind == GapBound::Lagrangian || *kind == GapBound::Split)
            lines.fail("unknown fastest bound '" + fastest[1] + "'");
        if(*kind == GapBound::Price || *kind == GapBound::PriceCentral)
            cert.fastestPrice = readPrices(fastest, 2);
        else if(fastest.size() != 2)
            lines.fail("expected 2 tokens");
        cert.fastest = *kind;
    }
    for(std::int64_t i = 0; i < r; ++i)
    {
        const auto& planHead = lines.next("plan", 3);
        if(lines.number(planHead[1]) != i + 1)
            lines.fail("plans must be listed in order");
        Plan plan;
        const auto planes = lines.number(planHead[2]);
        if(planes > Lines::kMaxCount)
            lines.fail("too many planes");
        for(std::int64_t k = 0; k < planes; ++k)
        {
            const auto& planeHead = lines.next("plane", 3);
            if(lines.number(planeHead[1]) != k + 1)
                lines.fail("planes must be listed in order");
            std::vector<Leg> legs;
            const auto count = lines.number(planeHead[2]);
            totalLegs += count;
            if(totalLegs > Lines::kMaxLegs)
                lines.fail("more than 10^7 legs");
            for(std::int64_t l = 0; l < count; ++l)
            {
                const auto& leg = lines.next("", 5);
                legs.push_back({static_cast<int>(lines.number(leg[0])), static_cast<int>(lines.number(leg[1])),
                                lines.number(leg[2]), lines.number(leg[3]), static_cast<int>(lines.number(leg[4])) - 1});
            }
            plan.planes.push_back(std::move(legs));
        }
        cert.plans.push_back(std::move(plan));
    }
    const auto gaps = lines.number(lines.next("lower-bounds", 2)[1]);
    for(std::int64_t i = 0; i < gaps; ++i)
    {
        const auto& gap = lines.next("", Lines::kAny);
        if(gap.size() < 2 || lines.number(gap[0]) != i + 1)
            lines.fail("lower bounds must be listed in order, as '<gap> <kind>'");
        const auto kind = kindFromName(gap[1]);
        const bool v1kind = kind == GapBound::Relaxed || kind == GapBound::Forest;
        if(!kind || *kind == GapBound::Closed || *kind == GapBound::Work || (cert.version == 1 && !v1kind))
            lines.fail("unknown lower bound '" + gap[1] + "'");
        cert.gaps.push_back(*kind);
        std::vector<Cost> mu;
        PriceProof prices;
        SplitProof split;
        if(*kind == GapBound::Lagrangian)
        {
            if(gap.size() != at(static_cast<int>(n)) + 2)
                lines.fail("a lagrangian bound lists one multiplier per city");
            for(std::size_t k = 2; k < gap.size(); ++k)
                mu.push_back(lines.signedNumber(gap[k]));
        }
        else if(*kind == GapBound::Price || *kind == GapBound::PriceCentral)
            prices = readPrices(gap, 2);
        else if(*kind == GapBound::Split)
        {
            if(gap.size() < 3)
                lines.fail("a split bound lists '<level>' and a tree");
            split.level = lines.number(gap[2]);
            std::size_t pos = 3;
            split.tree = readSplitTree(lines, gap, pos, n, 0);
            if(pos != gap.size())
                lines.fail("unexpected values after a split bound");
        }
        else if(gap.size() != 2)
            lines.fail("unexpected values after '" + gap[1] + "'");
        cert.multipliers.push_back(std::move(mu));
        cert.gapPrices.push_back(std::move(prices));
        cert.gapSplits.push_back(std::move(split));
    }
    lines.next("end", 1);
    if(!lines.done())
        throw std::runtime_error("certificate: content after 'end'");
    return cert;
}

CertificateCheck checkCertificate(const Certificate& cert)
{
    CertificateCheck report;
    const auto fail = [&](std::string why) { report.errors.push_back(std::move(why)); };
    const auto assumed = [&](const std::string& a) { return std::ranges::find(cert.assumptions, a) != cert.assumptions.end(); };
    const Instance& in = cert.instance;
    try
    {
        in.validate();
    }
    catch(const std::exception& e)
    {
        fail(std::string("invalid instance: ") + e.what());
        return report;
    }
    for(const auto& a : cert.assumptions)
        if(a != "S" && a != "A1" && a != kA1OrTriangle && a != "A1-NS" && a != kAlignedRoute && a != kHubTriangles && a != kHubTrianglesCI)
        {
            fail("unknown assumption '" + a + "'");
            return report;
        }
    if(cert.version == 1 && (!in.symmetric() || !assumed("S")))
    {
        fail("version 1 certificates need symmetric durations, assumed as S");
        return report;
    }
    if(assumed("S") && !in.symmetric())
    {
        fail("assumption S listed for non-symmetric durations");
        return report;
    }
    // T+AL: alignment is a property of the durations, which the certificate
    // holds, so it is tested; (T) is one of the central flights, which it does
    // not hold, so it is assumed.
    if(assumed(kAlignedRoute))
        if(const Alignment al = checkAlignment(in.d, in.dbar); !al.aligned)
        {
            const auto x = at(al.x), y = at(al.y);
            fail(std::string("assumption ") + kAlignedRoute + " listed for crossed durations: cities " + std::to_string(al.x + 1) + " and " +
                 std::to_string(al.y + 1) + " have d " + std::to_string(in.d[x]) + " < " + std::to_string(in.d[y]) + " and dbar " +
                 std::to_string(in.dbar[x]) + " > " + std::to_string(in.dbar[y]) + " (" + std::to_string(al.crossedPairs) +
                 (al.crossedPairs == 1 ? " crossed pair)" : " crossed pairs)"));
            return report;
        }
    const auto& f = cert.front;
    if(f.empty())
    {
        fail("the front is empty");
        return report;
    }
    for(std::size_t i = 0; i + 1 < f.size(); ++i)
        if(!(f[i].makespan < f[i + 1].makespan && f[i].cost > f[i + 1].cost))
        {
            // The gap obligations below assume a monotone list.
            fail("the points are not strictly increasing in makespan and decreasing in cost at point " + std::to_string(i + 1));
            return report;
        }
    if(cert.plans.size() != f.size() || cert.gaps.size() + 1 != f.size() || (cert.version >= 2 && cert.multipliers.size() != cert.gaps.size()))
    {
        fail("one plan per point and one lower bound per gap are required");
        return report;
    }

    // The listed central flights: two cities i < j, each pair once, and no
    // entry below what a listed assumption allows. An entry is a statement
    // about the central table, and so are the assumptions: together they must
    // not be contradictory. With entries the kind `odd` is not given (the
    // Lean checker verifies it for certificates without entries only).
    if(!cert.central.empty())
    {
        if(cert.version < 2)
        {
            fail("a central block needs version 2");
            return report;
        }
        const int n = in.n();
        std::vector<std::pair<int, int>> pairs;
        for(const CentralEntry& e : cert.central)
        {
            const std::string name = "central flight " + std::to_string(e.i + 1) + " " + std::to_string(e.j + 1);
            if(e.i < 0 || e.j >= n || e.i >= e.j)
            {
                fail(name + ": an entry names two cities i < j");
                continue;
            }
            if(e.duration < 0)
            {
                fail(name + ": a negative duration");
                continue;
            }
            pairs.emplace_back(e.i, e.j);
            const auto x = static_cast<std::size_t>(e.i), y = static_cast<std::size_t>(e.j);
            const Time hub = std::abs(in.d[x] - in.d[y]), goal = std::abs(in.dbar[x] - in.dbar[y]);
            if((assumed(kHubTriangles) || assumed(kAlignedRoute)) && e.duration < std::max(hub, goal))
                fail(name + ": the duration " + std::to_string(e.duration) + " is below what the hub triangles (T) allow, and the certificate lists T or T+AL");
            else if(assumed("A1-NS") && e.duration < std::min(in.d[x] + in.d[y], in.dbar[x] + in.dbar[y]))
                fail(name + ": the duration " + std::to_string(e.duration) + " violates (A1-NS), which the certificate lists");
            else if(assumed(kHubTrianglesCI) && e.duration < hub)
                fail(name + ": the duration " + std::to_string(e.duration) + " is below what the hub triangles through C_I (H) allow, and the certificate lists H");
        }
        std::ranges::sort(pairs);
        if(std::ranges::adjacent_find(pairs) != pairs.end())
            fail("a central flight is listed twice");
        if(cert.fastest == GapBound::Odd || std::ranges::find(cert.gaps, GapBound::Odd) != cert.gaps.end())
            fail("a certificate that lists central flights cannot use the odd bound");
        if(!report.errors.empty())
            return report;
    }

    // 1. Achieved.
    for(std::size_t i = 0; i < f.size(); ++i)
    {
        const PlanCheck check = cert.central.empty() ? checkPlan(in, cert.plans[i]) : checkPlan(in, cert.plans[i], cert.central);
        if(!check.ok)
            fail("plan " + std::to_string(i + 1) + " is infeasible: " + check.error);
        else if(check.cost != f[i].cost || check.makespan != f[i].makespan)
            fail("plan " + std::to_string(i + 1) + " has cost " + std::to_string(check.cost) + " and makespan " + std::to_string(check.makespan));
    }

    // 4. Nothing is cheaper than s * c_min.
    const Time s = in.landings();
    const Cost cmin = *std::ranges::min_element(in.c);
    if(f.back().cost != s * cmin)
        fail("the cheapest point's cost is not s * c_min = " + std::to_string(s * cmin));

    const LevelBounds bounds(in, f.back().makespan);
    bool usedA1 = false, usedSched = false, usedTriangles = false, usedPrice = false, usedOdd = false;
    // The odd bound (Corollary 5.18): with one plane, under the hub triangles
    // through C_I, which "H" states, a plan of makespan below M costs at least
    // the cheapest multiset of s = 2t - 1 landings of crossing weight d + dbar
    // at most M - 1. One plane is a property of the certificate: it is tested.
    // The table is in units of the gcd of the weights, built on first use.
    std::optional<OnePlaneTable> oddTable;
    Time oddScale = 1;
    const auto oddBelow = [&](Time makespan, std::string& why) -> std::optional<Cost> {
        if(in.p != 1)
        {
            why = "the odd bound needs one plane, and the certificate has " + std::to_string(in.p);
            return std::nullopt;
        }
        if(!assumed(kHubTrianglesCI))
        {
            why = std::string("the odd bound needs assumption ") + kHubTrianglesCI;
            return std::nullopt;
        }
        usedOdd = true;
        if(makespan <= 0)
            return kInfCost;
        if(!oddTable)
        {
            std::vector<Time> w(in.d.size());
            Time g = 0;
            for(std::size_t i = 0; i < w.size(); ++i)
            {
                w[i] = in.d[i] + in.dbar[i];
                g = std::gcd(g, w[i]);
            }
            oddScale = std::max<Time>(g, 1);
            for(Time& x : w)
                x /= oddScale;
            oddTable.emplace(w, in.c, static_cast<int>(s), std::max<Time>((f.back().makespan - 1) / oddScale, 0));
        }
        return oddPartitionCost(*oddTable, 1, static_cast<int>(s), (makespan - 1) / oddScale);
    };
    // The price bound (Proposition 3.8): verified on the least central table that
    // (T) allows, so it holds for every table under (T), which "T" and "T+AL" state.
    const bool triangles = assumed(kHubTriangles) || assumed(kAlignedRoute);
    const std::string needsTriangles = std::string("the price bound needs assumption ") + kHubTriangles + " or " + kAlignedRoute;
    // The kind `price-central`: the same bound on the listed central flights (the listed
    // duration for a listed pair, the least one that (T) allows for the others), so it holds
    // for every table under (T) that agrees with the entries (Theorem 8.13). It needs the block.
    const std::string needsTrianglesCentral = std::string("the price-central bound needs assumption ") + kHubTriangles + " or " + kAlignedRoute;
    const std::string needsBlock = "the price-central bound needs a central block";
    std::size_t usedPriceCentral = 0;
    // The kind `split`: case splits on the landings, on the same table (Theorem 8.15).
    std::size_t usedSplit = 0, splitCases = 0;
    // The bounds on role and scheduled configurations need every plan to be
    // weakly dominated by a scheduled configuration: Theorem 5.3 under A1-NS
    // (every plan, also with cities where d = dbar = 0), Theorem 5.12 under
    // T+AL (the durations are aligned, tested above).
    const bool sched = assumed("A1-NS") || assumed(kAlignedRoute);
    const std::string needsSched = std::string(" bound needs assumption A1-NS or ") + kAlignedRoute;
    const auto searchAllowed = [&](std::string& why) {
        if(!sched)
        {
            why = "the search" + needsSched;
            return false;
        }
        usedSched = true;
        return true;
    };
    // A lower bound of the given kind at level T, or a reason it cannot be used.
    const auto boundAt = [&](GapBound kind, Time T, Cost target, const std::vector<Cost>& mu, std::string& why) -> std::optional<Cost> {
        switch(kind)
        {
            case GapBound::Relaxed: return bounds.relaxed(T);
            case GapBound::Forest:
                // Sound under (S) and (A1) or (S) and (AΔ), which imply the hub
                // triangles of Theorem 4.4. Certificates list "A1" (read by the Lean checker
                // too); "A1|AD" spells out the same scope and is accepted as well.
                if(!in.symmetric() || (!assumed("A1") && !assumed(kA1OrTriangle)))
                {
                    why = std::string("the forest bound needs symmetric durations and assumption ") + kA1OrTriangle + " (or A1)";
                    return std::nullopt;
                }
                usedA1 = true;
                return bounds.forest(T);
            case GapBound::Search: break; // handled by the callers
            case GapBound::Roles:
            case GapBound::Lagrangian:
            case GapBound::Balanced:
                if(!sched)
                {
                    why = std::string("the ") + kindName(kind) + needsSched;
                    return std::nullopt;
                }
                usedSched = true;
                if(kind == GapBound::Roles)
                    return bounds.roles(T);
                if(kind == GapBound::Lagrangian)
                    return bounds.lagrangian(T, mu);
                if(auto v = bounds.balanced(T, target))
                    return v;
                why = "the balanced program gave up";
                return std::nullopt;
            case GapBound::Closed: break;
            case GapBound::Work: break;  // fastest point only, handled below
            case GapBound::Price: break; // handled by the callers
            case GapBound::PriceCentral: break; // handled by the callers
            case GapBound::Split: break;        // handled by the caller (gaps only)
            case GapBound::Odd: break;   // handled by the callers
        }
        why = "this bound does not apply here";
        return std::nullopt;
    };

    // 2. Nothing is faster than the first point.
    if(cert.version == 1 || cert.fastest == GapBound::Closed)
    {
        const Time segments = (s + in.p - 1) / in.p;
        const Time dmin = *std::ranges::min_element(in.d);
        if(!in.symmetric())
            fail("the closed-form fastest point needs symmetric durations");
        else if(f.front().makespan != 2 * dmin * segments)
            fail("the fastest point's makespan is not 2 * d_min * ceil(s / p) = " + std::to_string(2 * dmin * segments));
    }
    else if(cert.fastest == GapBound::Work)
    {
        // Proposition 3.7: under the hub triangles (T), which "T" and "T+AL"
        // both state on the central flights, no plan is faster than
        // ceil(s Phi / p), Phi = min_i (d_i + dbar_i) being the shortest route
        // from C_I to C_G. The first plan has this makespan, so it is the fastest.
        Time phi = in.d.front() + in.dbar.front();
        for(std::size_t i = 1; i < in.d.size(); ++i)
            phi = std::min(phi, in.d[i] + in.dbar[i]);
        const Time work = workBoundOf(phi, in.t, in.p);
        if(!assumed(kHubTriangles) && !assumed(kAlignedRoute))
            fail(std::string("fastest point: the work bound needs assumption ") + kHubTriangles + " or " + kAlignedRoute);
        else if(f.front().makespan != work)
            fail("fastest point: the work bound " + std::to_string(work) + " is not the fastest makespan " + std::to_string(f.front().makespan));
        else
            usedTriangles = true;
    }
    else if(cert.fastest == GapBound::Price)
    {
        // With the weights -mu: no plan has makespan at most M_1 - 1. Nothing
        // is faster than a first makespan of 0, whatever the bound.
        const Time first = f.front().makespan;
        if(first == 0)
        {
        }
        else if(!triangles)
            fail("fastest point: " + needsTriangles);
        else if(cert.fastestPrice.level + 1 != first)
            fail("fastest point: the price bound is at level " + std::to_string(cert.fastestPrice.level) + ", not M_1 - 1 = " + std::to_string(first - 1));
        else if(const PriceEvaluation e = evaluatePrice(in, cert.fastestPrice, false); !e.verified)
            fail("fastest point: the price bound does not verify: " + e.error);
        else if(!e.infeasible)
            fail("fastest point: the price bound does not rule out faster plans (p V + t rho = " + std::to_string(e.value) + " is not positive)");
        else
            usedPrice = true;
    }
    else if(cert.fastest == GapBound::PriceCentral)
    {
        // As `price`: nothing is faster than a first makespan of 0, whatever the bound.
        const Time first = f.front().makespan;
        if(first == 0)
        {
        }
        else if(cert.central.empty())
            fail("fastest point: " + needsBlock);
        else if(!triangles)
            fail("fastest point: " + needsTrianglesCentral);
        else if(cert.fastestPrice.level + 1 != first)
            fail("fastest point: the price-central bound is at level " + std::to_string(cert.fastestPrice.level) + ", not M_1 - 1 = " +
                 std::to_string(first - 1));
        else if(const PriceEvaluation e = evaluatePrice(in, cert.fastestPrice, false, cert.central); !e.verified)
            fail("fastest point: the price-central bound does not verify on the listed central flights: " + e.error);
        else if(!e.infeasible)
            fail("fastest point: the price-central bound does not rule out faster plans (p V + t rho = " + std::to_string(e.value) +
                 " is not positive)");
        else
            ++usedPriceCentral;
    }
    else if(cert.fastest == GapBound::Odd)
    {
        std::string why;
        const auto bound = oddBelow(f.front().makespan, why);
        if(!bound)
            fail("fastest point: " + why);
        else if(!isInf(*bound))
            fail("fastest point: the odd bound does not rule out faster plans");
    }
    else if(cert.fastest == GapBound::Search)
    {
        std::string why;
        if(searchAllowed(why))
        {
            const auto closed = bounds.search(bounds.level(f.front().makespan), kInfCost, f.front().makespan);
            if(!closed)
                fail("fastest point: the search gave up");
            else if(!*closed)
                fail("fastest point: the search finds a faster plan");
        }
        else
            fail("fastest point: " + why);
    }
    else
    {
        std::string why;
        const auto bound = boundAt(cert.fastest, bounds.level(f.front().makespan), kInfCost, {}, why);
        if(!bound)
            fail("fastest point: " + why);
        else if(!isInf(*bound))
            fail(std::string("fastest point: the ") + kindName(cert.fastest) + " bound does not rule out faster plans");
    }

    // 3. Gaps.
    for(std::size_t i = 0; i + 1 < f.size(); ++i)
    {
        std::string why;
        static const std::vector<Cost> none;
        const auto& mu = cert.version >= 2 ? cert.multipliers[i] : none;
        if(cert.gaps[i] == GapBound::Lagrangian && mu.size() != static_cast<std::size_t>(in.n()))
        {
            fail("gap " + std::to_string(i + 1) + ": one multiplier per city is required");
            continue;
        }
        if(cert.gaps[i] == GapBound::Price)
        {
            const std::string gap = "gap " + std::to_string(i + 1) + ": ";
            if(cert.gapPrices.size() != cert.gaps.size())
                fail(gap + "one price list per gap is required");
            else if(!triangles)
                fail(gap + needsTriangles);
            else if(cert.gapPrices[i].level + 1 != f[i + 1].makespan)
                fail(gap + "the price bound is at level " + std::to_string(cert.gapPrices[i].level) + ", not M_{i+1} - 1 = " +
                     std::to_string(f[i + 1].makespan - 1));
            else if(const PriceEvaluation e = evaluatePrice(in, cert.gapPrices[i], true); !e.verified)
                fail(gap + "the price bound does not verify: " + e.error);
            else if(e.bound < f[i].cost)
                fail(gap + "the price bound " + std::to_string(e.bound) + " is below the cost " + std::to_string(f[i].cost));
            else
                usedPrice = true;
            continue;
        }
        if(cert.gaps[i] == GapBound::PriceCentral)
        {
            const std::string gap = "gap " + std::to_string(i + 1) + ": ";
            if(cert.gapPrices.size() != cert.gaps.size())
                fail(gap + "one price list per gap is required");
            else if(cert.central.empty())
                fail(gap + needsBlock);
            else if(!triangles)
                fail(gap + needsTrianglesCentral);
            else if(cert.gapPrices[i].level + 1 != f[i + 1].makespan)
                fail(gap + "the price-central bound is at level " + std::to_string(cert.gapPrices[i].level) + ", not M_{i+1} - 1 = " +
                     std::to_string(f[i + 1].makespan - 1));
            else if(const PriceEvaluation e = evaluatePrice(in, cert.gapPrices[i], true, cert.central); !e.verified)
                fail(gap + "the price-central bound does not verify on the listed central flights: " + e.error);
            else if(e.bound < f[i].cost)
                fail(gap + "the price-central bound " + std::to_string(e.bound) + " is below the cost " + std::to_string(f[i].cost));
            else
                ++usedPriceCentral;
            continue;
        }
        if(cert.gaps[i] == GapBound::Split)
        {
            const std::string gap = "gap " + std::to_string(i + 1) + ": ";
            if(cert.gapSplits.size() != cert.gaps.size())
                fail(gap + "one tree of case splits per split gap is required");
            else if(!triangles)
                fail(gap + "the split bound needs assumption " + kHubTriangles + " or " + kAlignedRoute);
            else if(cert.gapSplits[i].level + 1 != f[i + 1].makespan)
                fail(gap + "the split bound is at level " + std::to_string(cert.gapSplits[i].level) + ", not M_{i+1} - 1 = " +
                     std::to_string(f[i + 1].makespan - 1));
            else if(const SplitEvaluation e = evaluateSplit(in, cert.gapSplits[i], cert.central); !e.verified)
                fail(gap + "the split bound does not verify: " + e.error);
            else if(e.bound < f[i].cost)
                fail(gap + "the split bound " + std::to_string(e.bound) + ", the least bound of its cases, is below the cost " + std::to_string(f[i].cost));
            else
            {
                ++usedSplit;
                splitCases += static_cast<std::size_t>(e.leaves);
            }
            continue;
        }
        if(cert.gaps[i] == GapBound::Odd)
        {
            const auto bound = oddBelow(f[i + 1].makespan, why);
            if(!bound)
                fail("gap " + std::to_string(i + 1) + ": " + why);
            else if(*bound < f[i].cost)
                fail("gap " + std::to_string(i + 1) + ": the odd bound " + (isInf(*bound) ? std::string("infinity") : std::to_string(*bound)) +
                     " is below the cost " + std::to_string(f[i].cost));
            continue;
        }
        if(cert.gaps[i] == GapBound::Search)
        {
            if(!searchAllowed(why))
                fail("gap " + std::to_string(i + 1) + ": " + why);
            else if(const auto closed = bounds.search(bounds.level(f[i + 1].makespan), f[i].cost, f[i + 1].makespan); !closed)
                fail("gap " + std::to_string(i + 1) + ": the search gave up");
            else if(!*closed)
                fail("gap " + std::to_string(i + 1) + ": the search finds a cheaper plan inside the gap");
            continue;
        }
        const auto bound = boundAt(cert.gaps[i], bounds.level(f[i + 1].makespan), f[i].cost, mu, why);
        if(!bound)
            fail("gap " + std::to_string(i + 1) + ": " + why);
        else if(*bound < f[i].cost)
            fail("gap " + std::to_string(i + 1) + ": the " + kindName(cert.gaps[i]) + " bound " + std::to_string(*bound) +
                 " is below the cost " + std::to_string(f[i].cost));
    }
    if(in.symmetric())
        report.relied.push_back("S");
    if(usedA1)
        report.relied.push_back(kA1OrTriangle);
    if(usedSched)
        report.relied.push_back(assumed("A1-NS") ? "A1-NS" : kAlignedRoute);
    // The work and price bounds rely on (T): "T" when it is listed, otherwise
    // "T+AL", once, whether or not the bounds above relied on it already.
    if((usedTriangles || usedPrice || usedPriceCentral > 0 || usedSplit > 0) &&
       (assumed(kHubTriangles) || std::ranges::find(report.relied, std::string(kAlignedRoute)) == report.relied.end()))
        report.relied.push_back(assumed(kHubTriangles) ? kHubTriangles : kAlignedRoute);
    if(usedOdd)
        report.relied.push_back(kHubTrianglesCI);
    report.reliedOdd = usedOdd;
    report.reliedWork = usedTriangles;
    report.reliedPrice = usedPrice;
    report.priceCentral = usedPriceCentral;
    report.split = usedSplit;
    report.splitCases = splitCases;
    report.centralFlights = cert.central.size();
    report.ok = report.errors.empty();
    return report;
}
} // namespace zeno
