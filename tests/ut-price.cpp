// Unit tests of the price bound (Proposition 3.8 of doc/theory/exact-front.md):
// the network of the least central table that (T) allows (zeno::triLowerFlights),
// the checkers' dynamic programs and verification (zeno::evaluatePrice), the
// solver's price search (zeno::searchPrices), its use in the non-symmetric
// bracket, and the certificate kind `price` in the reference checker; the same
// bound on listed central flights (zeno::listedFlights, the kind `price-central`); and
// case splits on the landings (zeno::evaluateSplit, the kind `split`).
#include <zeno/certificate.hpp>
#include <zeno/flights.hpp>
#include <zeno/ns.hpp>

#include <algorithm>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <optional>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace
{
int failures = 0;

void check(bool ok, const std::string& what)
{
    if(!ok)
    {
        if(++failures <= 20)
            std::cerr << "FAIL: " << what << "\n";
    }
}

std::size_t at(std::int64_t v) { return static_cast<std::size_t>(v); }

zeno::Instance instance(std::vector<zeno::Time> d, std::vector<zeno::Time> dbar, std::vector<zeno::Cost> c, int t, int p)
{
    zeno::Instance in;
    in.d = std::move(d);
    in.dbar = std::move(dbar);
    in.c = std::move(c);
    in.t = t;
    in.p = p;
    return in;
}

/// Example 5.10: d = (1, 3), dbar = (3, 1), c = (6, 1), t = 3, p = 2, a central flight of 2.
zeno::Instance example510()
{
    zeno::Instance in = instance({1, 3}, {3, 1}, {6, 1}, 3, 2);
    in.central = zeno::FlightTable{{0, 2}, {2, 0}};
    return in;
}

/// The prices of Shuttle.prices9 (Counterexamples.lean): every plan of makespan at most 9 costs
/// at least 15 under (T).
zeno::PriceProof prices9()
{
    return {9, 1, {{0, 1, 6}, {0, 2, 12}, {1, 2, 7}, {1, 3, 7}, {2, 3, 1}}};
}

constexpr std::int64_t kNone = std::numeric_limits<std::int64_t>::max();

/// An independent computation of min walk and min route, by relaxing the time-expanded network
/// until nothing changes (no layer structure, no round limit), for prices without a cycle of
/// duration 0 and negative weight.
std::pair<std::int64_t, std::int64_t> naive(const zeno::Instance& in, const zeno::PriceProof& proof, bool costs)
{
    const int n = in.n(), L = n + 2, goal = n + 1;
    const auto flights = zeno::triLowerFlights(in);
    const auto price = [&](int a, int b) {
        for(const auto& f : proof.prices)
            if(f.from == a && f.to == b)
                return f.price;
        return std::int64_t{0};
    };
    const auto land = [&](int b) { return b >= 1 && b <= n ? in.c[at(b - 1)] : 0; };
    std::vector<std::int64_t> V(at(proof.level + 1) * at(L), kNone);
    V[0] = 0;
    for(bool changed = true; changed;)
    {
        changed = false;
        for(zeno::Time tau = 0; tau <= proof.level; ++tau)
            for(int x = 0; x < L; ++x)
            {
                const std::int64_t v = V[at(tau) * at(L) + at(x)];
                if(v == kNone)
                    continue;
                const auto improve = [&](zeno::Time t2, int y, std::int64_t c) {
                    auto& cell = V[at(t2) * at(L) + at(y)];
                    if(c < cell)
                    {
                        cell = c;
                        changed = true;
                    }
                };
                if(tau < proof.level)
                    improve(tau + 1, x, v);
                for(const auto& f : flights)
                    if(f.from == x && tau + f.duration <= proof.level)
                        improve(tau + f.duration, f.to, v + (costs ? proof.q * land(f.to) : 0) - price(f.from, f.to));
            }
    }
    std::vector<std::int64_t> rho(at(L), kNone);
    rho[0] = 0;
    for(bool changed = true; changed;)
    {
        changed = false;
        for(const auto& f : flights)
            if(rho[at(f.from)] != kNone && rho[at(f.from)] + price(f.from, f.to) < rho[at(f.to)])
            {
                rho[at(f.to)] = rho[at(f.from)] + price(f.from, f.to);
                changed = true;
            }
    }
    return {V[at(proof.level) * at(L) + at(goal)], rho[at(goal)]};
}

/// A table that satisfies (T): the least one plus 0..2 (at least 1), as in E14.
zeno::FlightTable tableT(std::mt19937& rng, const std::vector<zeno::Time>& d, const std::vector<zeno::Time>& db)
{
    const std::size_t n = d.size();
    zeno::FlightTable D(n, std::vector<zeno::Time>(n, 0));
    for(std::size_t i = 0; i < n; ++i)
        for(std::size_t j = i + 1; j < n; ++j)
        {
            const zeno::Time low = std::max(std::max(d[i], d[j]) - std::min(d[i], d[j]), std::max(db[i], db[j]) - std::min(db[i], db[j]));
            D[i][j] = D[j][i] = std::max<zeno::Time>(1, low) + static_cast<zeno::Time>(rng() % 3);
        }
    return D;
}

void testNetwork()
{
    const zeno::Instance in = example510();
    const auto flights = zeno::triLowerFlights(in);
    check(flights.size() == 12, "Example 5.10 has n^2 + 4n = 12 flights on triLower");
    const auto duration = [&](int a, int b) -> zeno::Time {
        for(const auto& f : flights)
            if(f.from == a && f.to == b)
                return f.duration;
        return -1;
    };
    check(duration(0, 1) == 1 && duration(1, 0) == 1 && duration(0, 2) == 3 && duration(3, 1) == 3 && duration(2, 3) == 1,
          "hub flights last d and dbar");
    check(duration(1, 2) == 2 && duration(2, 1) == 2, "the central flight of triLower lasts max(|1 - 3|, |3 - 1|) = 2");
    check(duration(1, 1) == 0 && duration(2, 2) == 0, "self-loops last 0");
    check(duration(0, 3) == -1 && duration(3, 0) == -1 && duration(0, 0) == -1 && duration(3, 3) == -1, "no flight between hubs");
}

void testExample510()
{
    const zeno::Instance in = example510();
    const zeno::PriceEvaluation e = zeno::evaluatePrice(in, prices9(), true);
    check(e.verified, "the prices of Shuttle.prices9 verify: " + e.error);
    check(e.reachable && e.walk == -12 && e.route == 13 && e.value == 15 && e.bound == 15,
          "V(9, C_G) = -12, rho(C_G) = 13, bound 15, got " + std::to_string(e.walk) + ", " + std::to_string(e.route) + ", " + std::to_string(e.bound));
    // The same prices with q = 2 halve the price part: the bound drops.
    zeno::PriceProof half = prices9();
    half.q = 2;
    const zeno::PriceEvaluation h = zeno::evaluatePrice(in, half, true);
    check(h.verified && h.bound < 15, "doubling q without the prices weakens the bound");
    // Lemma 3.5 gives 4 at this level; the search finds 15 too.
    const zeno::PriceSearch s = zeno::searchPrices(in, 9, zeno::Cost{15});
    check(s.proof.has_value(), "the search certifies cost >= 15 at level 9 on Example 5.10");
    if(s.proof)
    {
        const zeno::PriceEvaluation f = zeno::evaluatePrice(in, *s.proof, true);
        check(f.verified && f.bound >= 15, "the search's proof evaluates to at least 15");
    }
    check(!zeno::searchPrices(in, 9, zeno::Cost{16}).proof, "no prices reach 16 at level 9 (a plan of cost 15 and makespan 8 exists)");
    // The fastest makespan under (T) is 8 (a plan through the central flight): level 7 is infeasible.
    const zeno::PriceSearch fast = zeno::searchPrices(in, 7, std::nullopt);
    check(fast.proof.has_value(), "the search proves that no plan has makespan at most 7");
    if(fast.proof)
        check(zeno::evaluatePrice(in, *fast.proof, false).infeasible, "the infeasibility proof evaluates");
    check(!zeno::searchPrices(in, 8, std::nullopt).proof, "no infeasibility proof at level 8");
}

void testRejections()
{
    const zeno::Instance in = example510();
    // A price above q c on a self-loop: a cycle of duration 0 with negative weight, so the walk
    // bound fails along it.
    zeno::PriceProof loop = prices9();
    loop.prices.push_back({1, 1, 7});
    const zeno::PriceEvaluation e = zeno::evaluatePrice(in, loop, true);
    check(!e.verified && e.error.find("fails along the flight 1 -> 1") != std::string::npos, "a negative self-loop fails verification: " + e.error);
    zeno::PriceProof equal = prices9();
    equal.prices.push_back({1, 1, 6});
    check(zeno::evaluatePrice(in, equal, true).verified, "a self-loop priced at exactly q c verifies");
    // Malformed prices.
    zeno::PriceProof bad = prices9();
    bad.prices.push_back({0, 3, 1});
    check(!zeno::evaluatePrice(in, bad, true).verified, "a price between the hubs is rejected");
    bad = prices9();
    bad.prices.push_back({0, 1, 2});
    check(!zeno::evaluatePrice(in, bad, true).verified, "two prices on one flight are rejected");
    bad = prices9();
    bad.prices.push_back({4, 1, 2});
    check(!zeno::evaluatePrice(in, bad, true).verified, "a location outside 0..n+1 is rejected");
    bad = prices9();
    bad.q = 0;
    check(!zeno::evaluatePrice(in, bad, true).verified, "q = 0 is rejected");
    // Overflow is caught, not undefined.
    bad = prices9();
    bad.q = std::int64_t{1} << 40;
    zeno::Instance big = in;
    big.c = {std::int64_t{1} << 36, 1};
    check(!zeno::evaluatePrice(big, bad, true).verified, "an overflowing q c is rejected");
}

void testRandom()
{
    std::mt19937 rng(2026);
    int instances = 0, compared = 0, certified = 0, infeasible = 0, ascentOnly = 0;
    zeno::PriceSearchOptions ascent;
    ascent.program = false;
    for(int trial = 0; trial < 120; ++trial)
    {
        const int n = 2 + static_cast<int>(rng() % 3);
        std::vector<zeno::Time> d(at(n)), db(at(n));
        std::vector<zeno::Cost> c(at(n));
        for(int i = 0; i < n; ++i)
        {
            d[at(i)] = 1 + static_cast<zeno::Time>(rng() % 6);
            db[at(i)] = 1 + static_cast<zeno::Time>(rng() % 6);
            c[at(i)] = static_cast<zeno::Cost>(rng() % 8);
        }
        if(d == db)
            continue;
        const int p = 1 + static_cast<int>(rng() % 2);
        const int t = p + static_cast<int>(rng() % 2);
        zeno::Instance in = instance(d, db, c, t, p);
        in.central = tableT(rng, d, db);
        ++instances;
        // Random prices on the flights of positive duration: the DP equals the naive relaxation.
        for(int k = 0; k < 3; ++k)
        {
            zeno::PriceProof proof;
            proof.level = 2 + static_cast<zeno::Time>(rng() % 20);
            proof.q = 1 + static_cast<std::int64_t>(rng() % 3);
            for(const auto& f : zeno::triLowerFlights(in))
                if(f.duration > 0 && rng() % 2)
                    proof.prices.push_back({f.from, f.to, static_cast<std::int64_t>(rng() % 9)});
            for(bool costs : {true, false})
            {
                const zeno::PriceEvaluation e = zeno::evaluatePrice(in, proof, costs);
                const auto [walk, route] = naive(in, proof, costs);
                check(e.verified, "random prices on flights of positive duration verify: " + e.error);
                check(e.reachable == (walk != kNone) && (!e.reachable || e.walk == walk) && e.route == route,
                      "the DP agrees with the naive relaxation");
                ++compared;
            }
        }
        // The bound never exceeds the cost of a plan the bracket achieves within the level, and
        // infeasibility is never claimed at the makespan of an achieved plan.
        zeno::SolveOptions options;
        options.threads = 1;
        options.switches.priceBound = false;
        const zeno::BracketResult bracket = zeno::solveBracket(in, options);
        for(std::size_t i = 0; i + 1 < bracket.upper.size(); ++i)
        {
            const zeno::Time level = bracket.upper[i + 1].makespan - 1;
            const zeno::PriceSearch s = zeno::searchPrices(in, level, bracket.upper[i].cost);
            ascentOnly += zeno::searchPrices(in, level, bracket.upper[i].cost, ascent).proof.has_value();
            check(s.proof.has_value() || !zeno::searchPrices(in, level, bracket.upper[i].cost, ascent).proof,
                  "the program misses no gap that the ascent alone certifies");
            if(!s.proof)
                continue;
            ++certified;
            const zeno::PriceEvaluation e = zeno::evaluatePrice(in, *s.proof, true);
            check(e.verified && e.bound >= bracket.upper[i].cost, "a found proof reaches its target");
            for(const auto& point : bracket.upper)
                if(point.makespan <= level)
                    check(e.bound <= point.cost, "the price bound never exceeds an achieved cost within its level");
        }
        const zeno::Time first = bracket.upper.front().makespan;
        if(const zeno::PriceSearch s = zeno::searchPrices(in, first - 1, std::nullopt); s.proof)
            ++infeasible;
        else
            check(!zeno::searchPrices(in, first - 1, std::nullopt, ascent).proof, "the program misses no fastest point that the ascent alone certifies");
        for(zeno::Time level : {first, first + 3})
            if(const zeno::PriceSearch s = zeno::searchPrices(in, level, std::nullopt); s.proof)
                check(false, "infeasibility claimed at or above the makespan of an achieved plan");
    }
    check(instances > 80 && compared > 400, "enough random instances");
    check(certified > 20, "the search certifies some gaps: " + std::to_string(certified));
    check(infeasible > 20, "the search certifies some fastest points: " + std::to_string(infeasible));
    check(certified >= ascentOnly, "the program certifies at least the gaps of the ascent");
    std::cout << "random: " << instances << " instances, " << compared << " DP comparisons, " << certified << " gaps (" << ascentOnly
              << " by the ascent alone) and " << infeasible << " fastest points certified\n";
}

/// The crossed instance of tests/aligned/price-crossed.dat.
zeno::Instance priceCrossed()
{
    zeno::Instance in = instance({2, 1, 4}, {8, 6, 6}, {1, 6, 6}, 3, 2);
    in.central = zeno::FlightTable{{0, 2, 2}, {2, 0, 3}, {2, 3, 0}};
    return in;
}

zeno::Certificate roundTrip(const zeno::Certificate& cert)
{
    std::stringstream text;
    zeno::writeCertificate(text, cert);
    return zeno::readCertificate(text);
}

bool mentions(const zeno::CertificateCheck& report, const std::string& text)
{
    return std::ranges::any_of(report.errors, [&](const std::string& e) { return e.find(text) != std::string::npos; });
}

void testBracket()
{
    const zeno::Instance in = priceCrossed();
    zeno::SolveOptions options;
    options.plans = true;
    options.threads = 1;
    const zeno::BracketResult on = zeno::solveBracket(in, options);
    options.switches.priceBound = false;
    const zeno::BracketResult off = zeno::solveBracket(in, options);
    check(on.upper == off.upper, "the price bound does not change the points");
    // BracketResult::exact() does not read the central flights (the bounds of `off` close every gap
    // under (A1-NS)); main.cpp counts only the bounds that hold for them (test price/off).
    check(on.exact() && std::ranges::none_of(off.gapPrice, [](const auto& g) { return g.has_value(); }), "only `on` has prices");
    check(on.fastestPrice.has_value() && !off.fastestPrice.has_value(), "the fastest point is certified by prices");
    check(on.gapPrice.size() == 3 && std::ranges::all_of(on.gapPrice, [](const auto& g) { return g.has_value(); }), "every gap is certified by prices");
    check(on.price.searched && on.price.gapsTried == 3 && on.price.gapsCertified == 3 && on.price.fastestCertified, "the price statistics");
    check(!off.price.searched, "nothing is searched with the switch off");
    for(std::size_t i = 0; i < on.gapPrice.size(); ++i)
        if(on.gapPrice[i])
            check(zeno::evaluatePrice(in, *on.gapPrice[i], true).bound >= on.upper[i].cost, "each gap's prices reach its cost");

    // A table that violates (T): no price search.
    zeno::Instance shortFlight = in;
    shortFlight.central = zeno::FlightTable{{0, 1, 2}, {1, 0, 3}, {2, 3, 0}}; // |8 - 6| = 2 > 1
    options.switches.priceBound = true;
    check(!zeno::solveBracket(shortFlight, options).price.searched, "no price search when the central flights violate (T)");

    // The certificate: every bound is `price`, under T, and the reference checker accepts it.
    const zeno::Certificate cert = zeno::makeBracketCertificate(in, on);
    check(cert.assumptions == std::vector<std::string>{"T"}, "the certificate lists T alone");
    check(cert.fastest == zeno::GapBound::Price && std::ranges::all_of(cert.gaps, [](zeno::GapBound g) { return g == zeno::GapBound::Price; }),
          "the certificate's kinds are price");
    const zeno::Certificate read = roundTrip(cert);
    check(read.fastestPrice == cert.fastestPrice && read.gapPrices == cert.gapPrices, "prices survive writing and reading");
    const zeno::CertificateCheck accepted = zeno::checkCertificate(read);
    check(accepted.ok && accepted.relied == std::vector<std::string>{"T"} && accepted.reliedPrice && !accepted.reliedWork,
          "the reference checker accepts it, relying on T for the price bound");

    // Rejections: no token, the wrong token, a wrong level, a negative self-loop, a bound below the cost,
    // an infeasibility proof that proves nothing.
    zeno::Certificate bad = read;
    bad.assumptions = {};
    check(mentions(zeno::checkCertificate(bad), "needs assumption T or T+AL"), "price without T or T+AL is rejected");
    bad.assumptions = {"A1-NS"};
    check(mentions(zeno::checkCertificate(bad), "needs assumption T or T+AL"), "price under A1-NS alone is rejected");
    bad = read;
    bad.gapPrices[0].level -= 1;
    check(mentions(zeno::checkCertificate(bad), "is at level"), "a price gap at the wrong level is rejected");
    bad = read;
    bad.gapPrices[2].prices.push_back({1, 1, 2 * bad.gapPrices[2].q});
    check(mentions(zeno::checkCertificate(bad), "fails along the flight 1 -> 1"), "a price that breaks an inequality is rejected");
    bad = read;
    for(auto& f : bad.gapPrices[2].prices)
        if(f.from == 1 && f.to == 4)
            f.price = 0;
    check(mentions(zeno::checkCertificate(bad), "is below the cost"), "a price bound below the cost is rejected");
    bad = read;
    bad.fastestPrice.prices.clear();
    check(mentions(zeno::checkCertificate(bad), "does not rule out faster plans"), "an empty infeasibility proof is rejected");
    bad = read;
    bad.assumptions = {"T+AL"};
    check(!zeno::checkCertificate(bad).ok, "T+AL is rejected for crossed durations");
}

/// The verdicts of the reference checker on the Lean test certificates that use `price`: the
/// accepted ones must be accepted, the rejected ones rejected (by the reader or the checker).
void testLeanCertificates()
{
    int seen = 0;
    for(const char* dir : {"accepted", "rejected"})
        for(const auto& entry : std::filesystem::directory_iterator(std::filesystem::path(ZS_LEAN_CERTIFICATES) / dir))
        {
            const std::string name = entry.path().filename().string();
            if(!name.starts_with("v2-price-"))
                continue;
            ++seen;
            std::ifstream file(entry.path());
            bool ok = false;
            try
            {
                ok = zeno::checkCertificate(zeno::readCertificate(file)).ok;
            }
            catch(const std::runtime_error&)
            {
                ok = false;
            }
            check(ok == (std::string(dir) == "accepted"), std::string(dir) + "/" + name + ": the reference checker disagrees");
        }
    check(seen >= 10, "the Lean test certificates with price are found: " + std::to_string(seen));
}

void testSizeCap()
{
    const zeno::Instance in = example510();
    zeno::PriceSearchOptions tight;
    tight.verifyWork = 50;
    check(zeno::searchPrices(in, 9, zeno::Cost{15}, tight).skipped, "a level beyond the verification cap is skipped");
    zeno::PriceSearchOptions little;
    little.work = 100;
    little.program = false;
    check(zeno::searchPrices(in, 9, zeno::Cost{15}, little).skipped, "a level beyond the work budget of the ascent is skipped");
    // With the program on, the ascent's budget does not matter where the program finds the prices.
    little.program = true;
    const zeno::PriceSearch s = zeno::searchPrices(in, 9, zeno::Cost{15}, little);
    check(s.proof.has_value() && s.byProgram && !s.skipped && s.iterations == 0, "the program does not use the ascent's budget");
    // A program that does not fit its own budget is not started: the search is the ascent's.
    zeno::PriceSearchOptions noProgram;
    noProgram.programWork = 10;
    const zeno::PriceProgram none = zeno::solvePriceProgram(in, 9, zeno::Cost{15}, noProgram);
    check(!none.ran && !none.proof && !none.finished && none.pivots == 0, "a program beyond its work budget is not started");
    zeno::PriceSearchOptions ascent;
    ascent.program = false;
    const zeno::PriceSearch a = zeno::searchPrices(in, 9, zeno::Cost{15}, ascent), b = zeno::searchPrices(in, 9, zeno::Cost{15}, noProgram);
    check(a.proof.has_value() && a.proof == b.proof && a.iterations == b.iterations && !b.program && !b.byProgram,
          "without its budget the program leaves the search to the ascent, unchanged");
    check(!zeno::solvePriceProgram(in, 9, zeno::Cost{15}, tight).ran, "the program skips a level beyond the verification cap");
}

/// One search of E18 (experiments/E18_gap_diagnosis): prices that reach the target exist, and the
/// ascent does not find them.
struct Missed
{
    zeno::Instance in;
    zeno::Time level;
    std::optional<zeno::Cost> target;
    const char* why;
    /// The ascent fails at any number of iterations tried (E18: up to 100,000), not only at its
    /// default: checked here. Otherwise only the program's side is checked.
    bool never = true;
};

std::vector<Missed> missedByTheAscent()
{
    return {
        // The optimum of the program is 25 + 1/6: above 25 by less than the ascent's steps resolve.
        {instance({2, 3, 9}, {5, 2, 7}, {5, 6, 0}, 4, 2), 25, zeno::Cost{26}, "an optimum 1/6 above the target minus one"},
        {instance({2, 3, 9}, {5, 2, 7}, {5, 6, 0}, 4, 2), 33, zeno::Cost{18}, "an optimum 1/5 above the target minus one"},
        // Fastest points: the prices need a denominator outside 1, 2, 3, 4, 6, 8, 12.
        {instance({5, 6, 9}, {9, 8, 4}, {2, 4, 6}, 5, 2), 54, std::nullopt, "a fastest point"},
        {instance({6, 9, 6, 5, 8}, {6, 7, 8, 7, 1}, {2, 2, 4, 5, 2}, 7, 3), 36, std::nullopt, "a fastest point, five cities"},
        // Cities 1 and 3 have the same durations: flights of duration 0 between them, whose prices are capped.
        // (The ascent finds these with five times its default iterations.)
        {instance({3, 5, 3}, {5, 2, 5}, {6, 7, 0}, 5, 2), 29, zeno::Cost{49}, "two cities with the same durations", false},
        // The map family: the optimum is 13.5, half above the target minus one.
        {instance({11, 20, 12}, {19, 15, 19}, {2, 1, 25}, 6, 3), 99, zeno::Cost{14}, "a map instance"},
    };
}

void testProgram()
{
    // Example 5.10: the program finds what the ascent finds, and finishes where no prices exist.
    const zeno::Instance in = example510();
    const zeno::PriceProgram found = zeno::solvePriceProgram(in, 9, zeno::Cost{15});
    check(found.ran && found.proof.has_value() && !found.finished && found.pivots > 0 && found.work > 0, "the program certifies cost >= 15 at level 9");
    if(found.proof)
        check(zeno::evaluatePrice(in, *found.proof, true).bound >= 15, "the program's proof evaluates to at least 15");
    const zeno::PriceProgram beyond = zeno::solvePriceProgram(in, 9, zeno::Cost{16});
    check(beyond.ran && !beyond.proof && beyond.finished, "the program finishes without prices for 16 at level 9");
    const zeno::PriceSearch stopped = zeno::searchPrices(in, 9, zeno::Cost{16});
    check(!stopped.proof && stopped.program && stopped.programFinished && stopped.iterations == 0, "the ascent is not run after the program's verdict");
    const zeno::PriceProgram fast = zeno::solvePriceProgram(in, 7, std::nullopt);
    check(fast.proof.has_value() && zeno::evaluatePrice(in, *fast.proof, false).infeasible, "the program proves that no plan has makespan at most 7");
    const zeno::PriceProgram open = zeno::solvePriceProgram(in, 8, std::nullopt);
    check(!open.proof && open.finished, "the program finishes without an infeasibility proof at level 8");
    // No walk reaches C_G within the level: any prices prove it.
    const zeno::PriceProgram unreachable = zeno::solvePriceProgram(in, 1, std::nullopt);
    check(unreachable.proof.has_value() && unreachable.proof->prices.empty() && unreachable.pivots == 0, "no walk within the level: empty prices");

    zeno::PriceSearchOptions ascent;
    ascent.program = false;
    for(const Missed& m : missedByTheAscent())
    {
        const std::string name = m.why;
        const bool costs = m.target.has_value();
        const zeno::PriceSearch before = zeno::searchPrices(m.in, m.level, m.target, ascent);
        check(!before.program && before.pivots == 0 && before.iterations > 0, name + ": the ascent alone runs no program");
        if(m.never)
            check(!before.proof, name + ": the ascent alone finds no prices");
        const zeno::PriceSearch after = zeno::searchPrices(m.in, m.level, m.target);
        check(after.proof.has_value() && after.byProgram && after.program && after.iterations == 0, name + ": the program finds prices");
        if(!after.proof)
            continue;
        const zeno::PriceEvaluation e = zeno::evaluatePrice(m.in, *after.proof, costs);
        check(e.verified && (costs ? e.bound >= *m.target : e.infeasible), name + ": the checkers' evaluation reaches the target");
        check(after.proof->level == m.level && after.proof->q >= 1 && after.proof->q <= zeno::PriceSearchOptions{}.maxDenominator,
              name + ": the level and the denominator");
        // The same search again gives the same prices.
        const zeno::PriceSearch again = zeno::searchPrices(m.in, m.level, m.target);
        check(again.proof == after.proof && again.pivots == after.pivots && again.evaluations == after.evaluations, name + ": the search is deterministic");
        // One more than the target is out of reach (the target is the cost of a plan within the level).
        if(costs)
        {
            const zeno::PriceSearch more = zeno::searchPrices(m.in, m.level, *m.target + 1);
            check(!more.proof, name + ": no prices reach the target plus one");
        }
    }
}

void testProgramChain()
{
    // The four gaps of tests/aligned/price-program.dat, in the order of the front: the program of a
    // gap starts from the basis of the gap before it.
    const zeno::Instance in = instance({11, 20, 12}, {19, 15, 19}, {2, 1, 25}, 6, 3);
    const std::vector<std::pair<zeno::Time, zeno::Cost>> gaps{{94, 18}, {97, 15}, {99, 14}, {104, 12}};
    constexpr std::uint64_t work = 200'000'000;
    const auto valid = [&](const zeno::PriceProgram& r, zeno::Time level, zeno::Cost target) {
        return r.ran && r.proof.has_value() && r.proof->level == level && zeno::evaluatePrice(in, *r.proof, true).bound >= target;
    };
    zeno::PricePrograms chain(in), again(in);
    int warm = 0, cold = 0;
    for(const auto& [level, target] : gaps)
    {
        const zeno::PriceProgram r = chain.solve(level, target, work), same = again.solve(level, target, work);
        check(valid(r, level, target), "the chain certifies the gap at level " + std::to_string(level));
        check(r.proof == same.proof && r.pivots == same.pivots && r.work == same.work, "two chains give the same prices");
        check(r.work <= work, "a program stays within its work");
        warm += r.pivots;
        const zeno::PriceProgram alone = zeno::solvePriceProgram(in, level, target);
        check(valid(alone, level, target), "the program alone certifies the gap at level " + std::to_string(level));
        cold += alone.pivots;
    }
    check(warm < cold, "the chain needs fewer pivots than four programs alone: " + std::to_string(warm) + " against " + std::to_string(cold));
    // A program without a target does not use the basis and does not disturb it; a lower level starts again.
    const zeno::PriceProgram fast = chain.solve(60, std::nullopt, work);
    check(fast.ran && (!fast.proof || zeno::evaluatePrice(in, *fast.proof, false).infeasible), "a program without a target inside a chain");
    check(valid(chain.solve(104, 12, work), 104, 12), "the same level again");
    check(valid(chain.solve(94, 18, work), 94, 18), "a lower level after a higher one");
    // One more than the cost of a plan within the level is out of reach, from a kept basis too.
    const zeno::PriceProgram beyond = chain.solve(94, 19, work);
    check(!beyond.proof && beyond.finished, "the chain finishes without prices for the target plus one");
    // Without work nothing runs, and the chain goes on afterwards.
    const zeno::PriceProgram none = chain.solve(97, 15, 0);
    check(!none.ran && !none.proof && !none.finished && none.work == 0, "a program without work does not run");
    check(valid(chain.solve(97, 15, work), 97, 15), "the chain after a program that did not run");
    // A budget that stops a program leaves no verdict; the next call goes on from its basis.
    int stoppedSeen = 0;
    for(std::uint64_t budget = 1; budget < work; budget *= 2)
    {
        zeno::PricePrograms cut(in);
        const zeno::PriceProgram stopped = cut.solve(99, 14, budget);
        check(stopped.work <= budget && (stopped.ran || (!stopped.proof && stopped.pivots == 0)), "a program stays within its work");
        check(!stopped.proof || valid(stopped, 99, 14), "a proof within a small budget is a proof");
        if(stopped.proof)
            break;
        check(!stopped.finished, "a program stopped by its work has no verdict");
        if(stopped.ran)
        {
            ++stoppedSeen;
            check(valid(cut.solve(99, 14, work), 99, 14), "the next program goes on from the basis of a stopped one");
        }
    }
    check(stoppedSeen > 0, "some budget stops the program after it started");
}

void testProgramBracket()
{
    // tests/aligned/price-program.dat: one gap of the front needs the program.
    zeno::Instance in = instance({11, 20, 12}, {19, 15, 19}, {2, 1, 25}, 6, 3);
    in.central = zeno::FlightTable{{0, 11, 5}, {11, 0, 15}, {5, 15, 0}};
    zeno::SolveOptions options;
    options.plans = true;
    options.threads = 1;
    const zeno::BracketResult on = zeno::solveBracket(in, options);
    options.threads = 3;
    const zeno::BracketResult threaded = zeno::solveBracket(in, options);
    options.threads = 1;
    options.switches.priceProgram = false;
    const zeno::BracketResult off = zeno::solveBracket(in, options);
    check(on.upper == off.upper && on.upper.size() == 5, "the program does not change the points");
    const auto certified = [](const zeno::BracketResult& r) { return std::ranges::count_if(r.gapPrice, [](const auto& g) { return g.has_value(); }); };
    check(certified(on) == 4 && certified(off) == 3, "four gaps certified by prices with the program, three without");
    for(std::size_t i = 0; i < off.gapPrice.size(); ++i)
        check(!off.gapPrice[i] || on.gapPrice[i], "a gap certified by the ascent is certified with the program");
    check(on.price.programSearches == 4 && on.price.programCertified == 4 && on.price.programWithoutPrices == 0 && on.price.programUnfinished == 0 &&
              on.price.pivots > 0 && on.price.iterations == 0,
          "the statistics of the program");
    check(off.price.programSearches == 0 && off.price.programCertified == 0 && off.price.pivots == 0 && off.price.iterations > 0,
          "no program with the switch off");
    check(on.gapPrice == threaded.gapPrice && on.price.pivots == threaded.price.pivots, "the prices do not depend on the threads");
    // The instance's work limit is shared among the searches: too small a share and no program
    // starts, so the result is the ascent's.
    options.switches.priceProgram = true;
    options.priceProgramWork = 100;
    const zeno::BracketResult starved = zeno::solveBracket(in, options);
    check(starved.price.programSearches == 0 && starved.gapPrice == off.gapPrice, "without work the programs do not start");
    // The certificate with the program's prices: every gap is `price`, and the reference checker accepts it.
    const zeno::Certificate cert = zeno::makeBracketCertificate(in, on);
    const zeno::CertificateCheck accepted = zeno::checkCertificate(roundTrip(cert));
    check(accepted.ok && accepted.reliedPrice, "the reference checker accepts the certificate with the program's prices");
}
/// d = (6, 8), dbar = (8, 1), c = (7, 9), a central flight of 8, t = 3, p = 2 (E18's class b2: the
/// first draw of its cell n = 2 that the price bound closes on the instance's table only). The
/// least table that (T) allows gives the flight 7.
zeno::Instance centralFastest()
{
    zeno::Instance in = instance({6, 8}, {8, 1}, {7, 9}, 3, 2);
    in.central = zeno::FlightTable{{0, 8}, {8, 0}};
    return in;
}

/// d = (6, 1, 2), dbar = (3, 8, 4), c = (2, 2, 9), central flights 7, 6, 4, t = 4, p = 3: two gaps
/// are closed by prices on the instance's table only, and the bounds rely on a flight that no plan flies.
zeno::Instance centralGaps()
{
    zeno::Instance in = instance({6, 1, 2}, {3, 8, 4}, {2, 2, 9}, 4, 3);
    in.central = zeno::FlightTable{{0, 7, 6}, {7, 0, 4}, {6, 4, 0}};
    return in;
}

/// The price bound on listed central flights (Theorem 8.13): the table, the evaluation, the
/// solver's stage (switch price-central), the certificate kind `price-central` and its mutants.
void testCentral()
{
    // The table of a certificate that lists central flights.
    const zeno::Instance ex = example510();
    const auto duration = [](const std::vector<zeno::PriceFlight>& flights, int a, int b) {
        for(const auto& f : flights)
            if(f.from == a && f.to == b)
                return f.duration;
        return zeno::Time{-1};
    };
    const auto least = zeno::triLowerFlights(ex);
    const auto none = zeno::listedFlights(ex, {});
    check(none.size() == least.size(), "without entries the table is the least one");
    for(std::size_t k = 0; k < least.size() && k < none.size(); ++k)
        check(none[k].from == least[k].from && none[k].to == least[k].to && none[k].duration == least[k].duration, "without entries the table is the least one");
    const auto listed = zeno::listedFlights(ex, {{0, 1, 5}, {0, 1, 9}});
    check(duration(listed, 1, 2) == 5 && duration(listed, 2, 1) == 5, "a listed pair lasts its first listed duration, in both directions");
    check(duration(listed, 1, 1) == 0 && duration(listed, 0, 1) == 1 && duration(listed, 2, 3) == 1 && duration(listed, 0, 3) == -1,
          "the self-loops, the hub flights and the missing flights do not change");
    check(zeno::centralTable(ex) == std::vector<zeno::CentralEntry>{{0, 1, 2}}, "the instance's table as entries");
    check(zeno::centralTable(centralGaps()) == std::vector<zeno::CentralEntry>{{0, 1, 7}, {0, 2, 6}, {1, 2, 4}}, "the instance's table as entries, three cities");
    // Longer flights never weaken the bound of the same prices here: Example 5.10's prices.
    check(zeno::evaluatePrice(ex, prices9(), true, {{0, 1, 2}}).bound == 15 && zeno::evaluatePrice(ex, prices9(), true, {{0, 1, 4}}).bound >= 15,
          "Example 5.10's prices on a listed flight");
    check(!zeno::evaluatePrice(ex, prices9(), true, {{0, 1, -1}}).verified, "a negative listed duration is not verified");

    // The fastest point of an instance of class b2.
    const zeno::Instance in = centralFastest();
    zeno::SolveOptions options;
    options.plans = true;
    options.threads = 1;
    const zeno::BracketResult on = zeno::solveBracket(in, options);
    options.switches.priceCentral = false;
    const zeno::BracketResult off = zeno::solveBracket(in, options);
    options.switches.priceCentral = true;
    check(on.upper == off.upper, "the stage does not change the points");
    check(on.exact() && !off.exact() && !off.fastestPrice && !off.usesPriceCentral() && off.priceCentral.empty() && !off.price.centralSearched,
          "with the switch off the fastest point stays open");
    check(on.fastestPrice.has_value() && on.fastestPriceCentral && on.usesPriceCentral(), "the fastest point is certified on the instance's table");
    check(on.priceCentral == std::vector<zeno::CentralEntry>{{0, 1, 8}}, "the flight the bound relies on is listed");
    check(std::ranges::none_of(on.gapPriceCentral, [](char c) { return c != 0; }) && std::ranges::all_of(on.gapPrice, [](const auto& g) { return g.has_value(); }),
          "the gaps keep the least table");
    check(on.price.centralSearched && on.price.centralFastestTried && on.price.centralFastestCertified && on.price.centralGapsTried == 0 &&
              on.price.centralPairs == 1 && on.price.centralListed == 0 && !on.price.fastestCertified,
          "the statistics of the stage");
    if(on.fastestPrice)
    {
        const zeno::PriceProof& proof = *on.fastestPrice;
        check(zeno::evaluatePrice(in, proof, false, on.priceCentral).infeasible, "the prices rule out the level on the listed flight");
        check(!zeno::evaluatePrice(in, proof, false).infeasible, "and not on the least table that (T) allows");
        check(!zeno::evaluatePrice(in, proof, false, {{0, 1, 7}}).infeasible, "nor with the listed duration lowered to the least one");
        check(!zeno::solvePriceProgram(in, proof.level, std::nullopt).proof, "no prices rule out the level on the least table");
        const zeno::PriceProgram direct = zeno::solvePriceProgram(in, proof.level, std::nullopt, {}, zeno::centralTable(in));
        check(direct.proof == on.fastestPrice, "the stage is the program on the instance's table");
    }
    const zeno::BracketResult again = zeno::solveBracket(in, options);
    check(again.fastestPrice == on.fastestPrice && again.gapPrice == on.gapPrice && again.priceCentral == on.priceCentral, "the stage is deterministic");
    options.switches.priceProgram = false;
    check(!zeno::solveBracket(in, options).usesPriceCentral(), "no stage without the programs");
    options.switches.priceProgram = true;

    // The certificate: `fastest price-central`, the flight in the block, both read back and accepted.
    const zeno::Certificate cert = zeno::makeBracketCertificate(in, on);
    check(cert.fastest == zeno::GapBound::PriceCentral && cert.central == on.priceCentral && cert.assumptions == std::vector<std::string>{"T"},
          "the certificate has the kind price-central, the block and T");
    check(std::ranges::all_of(cert.gaps, [](zeno::GapBound g) { return g == zeno::GapBound::Price; }), "its gaps are price");
    const zeno::Certificate read = roundTrip(cert);
    check(read.fastest == cert.fastest && read.fastestPrice == cert.fastestPrice && read.central == cert.central && read.gaps == cert.gaps,
          "the kind and the block survive writing and reading");
    const zeno::CertificateCheck accepted = zeno::checkCertificate(read);
    check(accepted.ok && accepted.priceCentral == 1 && accepted.centralFlights == 1 && accepted.relied == std::vector<std::string>{"T"},
          "the reference checker accepts it" + (accepted.errors.empty() ? std::string() : ": " + accepted.errors[0]));
    check(!zeno::noCertificateReason(in, on).has_value(), "nothing stands in the way of the certificate");

    // Mutants. Each must be rejected.
    zeno::Certificate bad = read;
    bad.fastest = zeno::GapBound::Price;
    check(mentions(zeno::checkCertificate(bad), "does not rule out faster plans"), "the same prices as `price`, on the least table, are rejected");
    bad = read;
    bad.assumptions = {};
    check(mentions(zeno::checkCertificate(bad), "the price-central bound needs assumption T or T+AL"), "price-central without T or T+AL is rejected");
    bad = read;
    bad.fastestPrice.level -= 1;
    check(mentions(zeno::checkCertificate(bad), "the price-central bound is at level"), "price-central at the wrong level is rejected");
    bad = read;
    bad.fastestPrice.prices.clear();
    check(mentions(zeno::checkCertificate(bad), "the price-central bound does not rule out faster plans"), "price-central without prices is rejected");
    bad = read;
    bad.fastestPrice.q = 0;
    check(mentions(zeno::checkCertificate(bad), "does not verify on the listed central flights"), "price-central with q = 0 is rejected");
    bad = read;
    bad.central.front().duration = 6;
    check(mentions(zeno::checkCertificate(bad), "below what the hub triangles (T) allow"), "a listed duration below (T) is rejected");
    bad = read;
    bad.central.clear();
    check(mentions(zeno::checkCertificate(bad), "the price-central bound needs a central block"), "price-central without the block is rejected");

    // Three cities: two gaps on the instance's table, and a listed flight that no plan flies.
    const zeno::Instance three = centralGaps();
    const zeno::BracketResult r3 = zeno::solveBracket(three, options);
    check(r3.exact() && r3.usesPriceCentral() && !r3.fastestPriceCentral, "three cities: exact with gaps on the instance's table");
    const std::vector<zeno::CentralEntry> flown = zeno::centralFlightsOf(three, r3.plans);
    const std::vector<zeno::CentralEntry> table = zeno::centralTable(three);
    check(r3.priceCentral.size() == 2 && flown.size() == 1 && r3.price.centralListed == 1 && r3.price.centralPairs == 3,
          "three cities: one flight flown, one more for the bounds, of three pairs");
    for(const zeno::CentralEntry& e : flown)
        check(std::ranges::find(r3.priceCentral, e) != r3.priceCentral.end(), "the flights the plans fly are listed");
    for(const zeno::CentralEntry& e : r3.priceCentral)
        check(std::ranges::find(table, e) != table.end(), "a listed flight has the duration of the instance's table");
    // Every bound verifies on the listed flights, and no listed flight that the plans do not fly can be dropped.
    const auto verifies = [&](const std::vector<zeno::CentralEntry>& entries) {
        for(std::size_t i = 0; i < r3.gapPrice.size(); ++i)
            if(r3.gapPriceCentral[i] && zeno::evaluatePrice(three, *r3.gapPrice[i], true, entries).bound < r3.upper[i].cost)
                return false;
        return true;
    };
    check(verifies(r3.priceCentral) && verifies(table), "the bounds verify on the listed flights, and on the whole table");
    for(const zeno::CentralEntry& e : r3.priceCentral)
        if(std::ranges::find(flown, e) == flown.end())
        {
            std::vector<zeno::CentralEntry> without;
            for(const zeno::CentralEntry& other : r3.priceCentral)
                if(other != e)
                    without.push_back(other);
            check(!verifies(without), "a flight listed for the bounds alone is needed");
        }
    const zeno::Certificate cert3 = roundTrip(zeno::makeBracketCertificate(three, r3));
    const zeno::CertificateCheck accepted3 = zeno::checkCertificate(cert3);
    check(cert3.central == r3.priceCentral && accepted3.ok && accepted3.priceCentral == 2 && accepted3.reliedPrice,
          "three cities: the certificate is accepted" + (accepted3.errors.empty() ? std::string() : ": " + accepted3.errors[0]));
    // Mutants of the entries: the flight that only the bounds use is removed, or lowered to the least duration that (T) allows.
    for(std::size_t k = 0; k < cert3.central.size(); ++k)
    {
        if(std::ranges::find(flown, cert3.central[k]) != flown.end())
            continue;
        bad = cert3;
        bad.central.erase(bad.central.begin() + static_cast<std::ptrdiff_t>(k));
        check(mentions(zeno::checkCertificate(bad), "the price-central bound"), "an entry removed is rejected");
        bad = cert3;
        const auto x = at(bad.central[k].i), y = at(bad.central[k].j);
        bad.central[k].duration = std::max(std::abs(three.d[x] - three.d[y]), std::abs(three.dbar[x] - three.dbar[y]));
        check(mentions(zeno::checkCertificate(bad), "the price-central bound"), "a listed duration lowered to the least one is rejected");
        bad = cert3;
        bad.central[k].duration += 1; // a longer flight: another table, for which the bound holds as well
        check(zeno::checkCertificate(bad).ok, "a longer listed duration is another table, and the bound holds for it");
    }
    bad = cert3;
    for(std::size_t i = 0; i < bad.gaps.size(); ++i)
        if(bad.gaps[i] == zeno::GapBound::PriceCentral)
            for(auto& f : bad.gapPrices[i].prices)
                f.price /= 2;
    check(mentions(zeno::checkCertificate(bad), "the price-central bound"), "halved prices are rejected");
}

/// The certificate guard of the command line (fixed in d4ae314): a front whose gaps the bracket
/// leaves open and prices certify is exact, and its certificate can be made and is accepted.
void testOpenGapsByPrices()
{
    // tests/price-central/open-gaps.dat (E15's cell asymmetric-between-hubs, n = 6, p = 4, t = 12, draw 75).
    zeno::Instance in = instance({6, 16, 16, 7, 22, 15}, {27, 21, 17, 23, 13, 17}, {26, 11, 22, 35, 14, 26}, 12, 4);
    in.central = zeno::FlightTable{{0, 11, 16, 7, 17, 15}, {11, 0, 18, 13, 8, 16}, {16, 18, 0, 9, 17, 2},
                                   {7, 13, 9, 0, 16, 8},   {17, 8, 17, 16, 0, 15}, {15, 16, 2, 8, 15, 0}};
    zeno::SolveOptions options;
    options.plans = true;
    options.threads = 1;
    options.refineSeconds = 3600; // the refinement takes about 5 s, far longer under the sanitizers: no wall-clock limit
    // Without the fast path of the balanced program (switch role-dp), which
    // closes the gap by itself, one gap stays open for the prices.
    zeno::applySwitches(options.switches, "role-dp=off");
    const zeno::BracketResult r = zeno::solveBracket(in, options);
    std::size_t open = 0;
    for(std::size_t i = 0; i < r.gapProof.size(); ++i)
    {
        const bool byPrice = i < r.gapPrice.size() && r.gapPrice[i].has_value();
        open += r.gapProof[i] == zeno::GapProof::Open;
        check(r.gapProof[i] != zeno::GapProof::Open || byPrice, "every gap the bracket leaves open is certified by prices");
    }
    check(open > 0, "the bracket leaves some gap open: " + std::to_string(open));
    check(r.exact(), "a front whose open gaps are all certified by prices is exact");
    check(!zeno::noCertificateReason(in, r).has_value(), "and a certificate can state it");
    const zeno::CertificateCheck verdict = zeno::checkCertificate(roundTrip(zeno::makeBracketCertificate(in, r)));
    check(verdict.ok, "its certificate is accepted" + (verdict.errors.empty() ? std::string() : ": " + verdict.errors[0]));
}
/// The small instance of the kind `split` (lean/test/instances/v2split.dat): d = (3, 8),
/// dbar = (7, 4), c = (8, 3), t = 3, p = 2, a central flight of 10. The price bound stops at 26
/// below makespan 26, whatever the prices; the cost to prove is 27.
zeno::Instance splitInstance()
{
    zeno::Instance in = instance({3, 8}, {7, 4}, {8, 3}, 3, 2);
    in.central = zeno::FlightTable{{0, 10}, {10, 0}};
    return in;
}

zeno::SplitTree splitLeaf(std::int64_t q, std::vector<std::pair<int, std::int64_t>> charges, std::vector<zeno::FlightPrice> prices)
{
    zeno::SplitTree leaf;
    leaf.q = q;
    leaf.charges = std::move(charges);
    leaf.prices = std::move(prices);
    return leaf;
}

zeno::SplitTree splitBranch(int city, std::int64_t k, zeno::SplitTree low, zeno::SplitTree high)
{
    zeno::SplitTree node;
    node.leaf = false;
    node.city = city;
    node.k = k;
    node.children = {std::move(low), std::move(high)};
    return node;
}

/// The kind `split` (Proposition 8.14, Theorem 8.15): zeno::evaluateSplit, the boxes of the
/// branches, zeno::applySplits and the certificates of the Lean tests.
void testSplit()
{
    const zeno::Instance in = splitInstance();
    // At most 2 landings in city 1: a charge of 57 on it. At least 3: a charge of -2.
    const zeno::SplitTree low = splitLeaf(1, {{0, 57}}, {{0, 1, 94}, {0, 2, 218}, {1, 2, 124}, {1, 3, 186}, {2, 3, 62}});
    const zeno::SplitTree high = splitLeaf(1, {{0, -2}}, {{0, 1, 6}, {0, 2, 12}, {1, 2, 9}, {1, 3, 9}, {2, 3, 3}});
    zeno::SplitProof proof;
    proof.level = 25;
    proof.tree = splitBranch(0, 2, low, high);
    const zeno::SplitEvaluation e = zeno::evaluateSplit(in, proof);
    check(e.verified && e.bound >= 27 && e.leaves == 2 && e.depth == 1, "the tree of the small instance closes its gap: bound " + std::to_string(e.bound));
    // Without charges a leaf is the price bound: evaluatePrice gives the same number.
    zeno::SplitProof plain;
    plain.level = 25;
    plain.tree = splitLeaf(1, {}, high.prices);
    zeno::PriceProof prices;
    prices.level = 25;
    prices.q = 1;
    prices.prices = high.prices;
    const zeno::SplitEvaluation leaf = zeno::evaluateSplit(in, plain);
    const zeno::PriceEvaluation price = zeno::evaluatePrice(in, prices, true);
    check(leaf.verified && price.verified && leaf.bound == price.bound && leaf.bound < 27, "a leaf without charges is the price bound, below the cost");
    // The high case alone, in the box of all plans, is below the cost; the low one has no upper end there.
    zeno::SplitProof one = proof;
    one.tree = high;
    check(zeno::evaluateSplit(in, one).verified && zeno::evaluateSplit(in, one).bound < 27, "the high case alone does not close the gap");
    one.tree = low;
    check(!zeno::evaluateSplit(in, one).verified, "a positive charge needs an upper end");
    // The cases swapped, a branch at another number, a charge that makes the self-loop negative: rejected or too low.
    zeno::SplitProof bad = proof;
    bad.tree = splitBranch(0, 2, high, low);
    check(!zeno::evaluateSplit(in, bad).verified, "the cases swapped do not verify");
    bad.tree = splitBranch(0, 3, low, high);
    check(zeno::evaluateSplit(in, bad).bound < 27, "a branch at 3 does not close the gap");
    bad.tree = splitBranch(0, 2, low, splitLeaf(1, {{0, -9}}, high.prices));
    check(!zeno::evaluateSplit(in, bad).verified, "a charge below -q c(x) fails on the self-loop of the city");
    bad.tree = splitBranch(2, 2, low, high);
    check(!zeno::evaluateSplit(in, bad).verified, "a branch on a city out of range does not verify");
    // A branch inside a case restricts the box again: at most 2, then at most 1 or at least 2.
    zeno::SplitProof nested = proof;
    nested.tree = splitBranch(0, 2, splitBranch(0, 1, low, low), high);
    const zeno::SplitEvaluation n = zeno::evaluateSplit(in, nested);
    check(n.verified && n.bound >= 27 && n.leaves == 3 && n.depth == 2, "a city may be split twice");

    // The bracket: the gap is not certified without the tree, and is with it; the certificate is accepted.
    zeno::SolveOptions options;
    options.plans = true;
    options.threads = 1;
    zeno::BracketResult r = zeno::solveBracket(in, options);
    check(r.upper.size() == 3 && zeno::noCertificateReason(in, r).has_value(), "three points, and no certificate can state the front");
    bool threw = false;
    try
    {
        (void)zeno::makeBracketCertificate(in, r);
    }
    catch(const std::invalid_argument&)
    {
        threw = true;
    }
    check(threw, "no certificate without the tree");
    zeno::SplitProof wrongLevel = proof;
    wrongLevel.level = 24;
    check(zeno::applySplits(in, r, {wrongLevel, bad}) == 0 && !r.bySplit(0), "a tree at another level or that does not verify is ignored");
    check(zeno::applySplits(in, r, {wrongLevel, proof}) == 1 && r.bySplit(0) && !r.bySplit(1), "the tree certifies the first gap only");
    check(!zeno::noCertificateReason(in, r).has_value(), "with the tree a certificate can state the front");
    const zeno::Certificate cert = roundTrip(zeno::makeBracketCertificate(in, r));
    check(cert.gaps.at(0) == zeno::GapBound::Split && cert.gaps.at(1) == zeno::GapBound::Price, "the certificate has the kind split for the first gap");
    const zeno::CertificateCheck verdict = zeno::checkCertificate(cert);
    check(verdict.ok && verdict.split == 1 && verdict.splitCases == 2, "its certificate is accepted" + (verdict.errors.empty() ? std::string() : ": " + verdict.errors[0]));

    // The certificates of the Lean tests with the kind.
    int seen = 0;
    for(const char* dir : {"accepted", "rejected"})
        for(const auto& entry : std::filesystem::directory_iterator(std::filesystem::path(ZS_LEAN_CERTIFICATES) / dir))
        {
            const std::string name = entry.path().filename().string();
            if(!name.starts_with("v2-split"))
                continue;
            ++seen;
            std::ifstream file(entry.path());
            bool ok = false;
            try
            {
                ok = zeno::checkCertificate(zeno::readCertificate(file)).ok;
            }
            catch(const std::runtime_error&)
            {
                ok = false;
            }
            check(ok == (std::string(dir) == "accepted"), std::string(dir) + "/" + name + ": the reference checker disagrees");
        }
    check(seen >= 18, "the Lean test certificates with split are found: " + std::to_string(seen));
}
} // namespace

int main()
{
    try
    {
        testNetwork();
        testExample510();
        testRejections();
        testRandom();
        testBracket();
        testLeanCertificates();
        testSizeCap();
        testProgram();
        testProgramChain();
        testProgramBracket();
        testCentral();
        testOpenGapsByPrices();
        testSplit();
    }
    catch(const std::exception& e)
    {
        std::cerr << "exception: " << e.what() << "\n";
        return 1;
    }
    if(failures)
    {
        std::cerr << failures << " failure(s)\n";
        return EXIT_FAILURE;
    }
    std::cout << "ut-price: all tests passed\n";
    return 0;
}
