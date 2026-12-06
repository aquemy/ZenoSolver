#include <zeno/graph.hpp>

#include "text_reader.hpp"

#include <algorithm>
#include <istream>
#include <limits>
#include <ostream>
#include <sstream>
#include <stdexcept>

namespace zeno
{
using detail::Lines;

namespace
{
std::size_t at(std::int64_t v) { return static_cast<std::size_t>(v); }

/// Integers of the checker of format v3: the reader bounds every value by 2^36
/// and every count by 10^7, so no sum or product below leaves this range, and
/// the checker computes what the Lean checker computes in unbounded integers.
using Wide = __int128;
constexpr Wide kTopW = std::numeric_limits<Wide>::max(); // "no walk": +infinity

bool leTop(Wide x, Wide y) { return y == kTopW || (x != kTopW && x <= y); }
Wide addTop(Wide x, Wide w) { return x == kTopW ? kTopW : x + w; }

/// floor(a / q) for q >= 1 (Lean's Int division by a positive number).
Wide floorDiv(Wide a, Wide q)
{
    Wide quotient = a / q;
    if(a % q != 0 && a < 0)
        --quotient;
    return quotient;
}

Cost clampCost(Wide v) { return v >= Wide{kInfCost} ? kInfCost : static_cast<Cost>(v); }

/// The header `graph n t p`, the line `c` and the block `flights`, shared by both formats.
GraphInstance readGraphHead(Lines& lines)
{
    GraphInstance g;
    const auto& head = lines.next("graph", 4);
    const auto n = lines.number(head[1]), t = lines.number(head[2]), p = lines.number(head[3]);
    if(n > Lines::kMaxCount || t > Lines::kMaxCount || p > Lines::kMaxCount)
        lines.fail("n, t and p are limited to 100000 by this reader");
    g.n = static_cast<int>(n);
    g.t = static_cast<int>(t);
    g.p = static_cast<int>(p);
    const auto& costs = lines.next("c", at(n) + 1);
    for(std::size_t i = 1; i < costs.size(); ++i)
        g.c.push_back(lines.number(costs[i]));
    const auto k = lines.number(lines.next("flights", 2)[1]);
    if(k > Lines::kMaxLegs)
        lines.fail("too many flights");
    for(std::int64_t e = 0; e < k; ++e)
    {
        const auto& f = lines.next("", 3);
        g.flights.push_back({static_cast<int>(std::min<std::int64_t>(lines.number(f[0]), Lines::kMaxCount + 2)),
                             static_cast<int>(std::min<std::int64_t>(lines.number(f[1]), Lines::kMaxCount + 2)), lines.number(f[2])});
    }
    return g;
}

void writeGraphHead(std::ostream& out, const GraphInstance& g)
{
    out << "graph " << g.n << " " << g.t << " " << g.p << "\n";
    out << "c";
    for(Cost v : g.c)
        out << " " << v;
    out << "\n";
    out << "flights " << g.flights.size() << "\n";
    for(const GraphFlight& f : g.flights)
        out << f.from << " " << f.to << " " << f.duration << "\n";
}

std::string pairName(int a, int b) { return std::to_string(a) + " -> " + std::to_string(b); }
} // namespace

std::optional<std::string> GraphInstance::invalid() const
{
    if(n < 0 || t < 0)
        return "n and t must be non-negative";
    if(p < 1)
        return "the instance needs at least one plane (p >= 1)";
    if(c.size() != at(n))
        return "c lists one landing cost per city";
    for(Cost v : c)
        if(v < 0)
            return "landing costs must be non-negative";
    std::vector<std::pair<int, int>> pairs;
    for(const GraphFlight& f : flights)
    {
        if(f.from < 0 || f.from > n + 1 || f.to < 0 || f.to > n + 1)
            return "the flight " + pairName(f.from, f.to) + " names a location outside 0.." + std::to_string(n + 1);
        if(f.duration < 0)
            return "durations must be non-negative";
        pairs.emplace_back(f.from, f.to);
    }
    std::ranges::sort(pairs);
    if(const auto it = std::ranges::adjacent_find(pairs); it != pairs.end())
        return "the flight " + pairName(it->first, it->second) + " is listed twice";
    return std::nullopt;
}

GraphInstance readGraphInstance(std::istream& in)
{
    Lines lines(in, "graph");
    const auto& header = lines.next("zeno-graph", 2);
    if(header[1] != "1")
        lines.fail("unsupported version " + header[1]);
    GraphInstance g = readGraphHead(lines);
    lines.next("end", 1);
    if(!lines.done())
        throw std::runtime_error("graph: content after 'end'");
    if(const auto why = g.invalid())
        throw std::runtime_error("graph: " + *why);
    return g;
}

void writeGraphInstance(std::ostream& out, const GraphInstance& instance)
{
    out << "zeno-graph 1\n";
    writeGraphHead(out, instance);
    out << "end\n";
}

void writeGraphCertificate(std::ostream& out, const GraphCertificate& cert)
{
    const GraphInstance& g = cert.instance;
    out << "zeno-certificate 3\n";
    writeGraphHead(out, g);
    out << "front " << cert.front.size() << "\n";
    for(const FrontPoint& point : cert.front)
        out << point.cost << " " << point.makespan << "\n";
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
    out << "fastest";
    detail::writeSplitTree(out, cert.fastest);
    out << "\n";
    out << "lower-bounds " << cert.gaps.size() << "\n";
    for(std::size_t i = 0; i < cert.gaps.size(); ++i)
    {
        out << i + 1;
        detail::writeSplitTree(out, cert.gaps[i]);
        out << "\n";
    }
    out << "floor";
    detail::writeSplitTree(out, cert.floor);
    out << "\n";
    out << "end\n";
}

std::optional<std::string> certificateVersion(const std::string& text)
{
    std::istringstream in(text);
    for(std::string line; std::getline(in, line);)
    {
        std::istringstream words(line);
        std::vector<std::string> tokens;
        for(std::string w; words >> w;)
            tokens.push_back(w);
        if(tokens.empty() || tokens.front().starts_with('#'))
            continue;
        if(tokens.size() == 2 && tokens[0] == "zeno-certificate")
            return tokens[1];
        return std::nullopt;
    }
    return std::nullopt;
}

GraphCertificate readGraphCertificate(std::istream& input)
{
    Lines lines(input);
    GraphCertificate cert;
    const auto& header = lines.next("zeno-certificate", 2);
    if(header[1] != "3")
        lines.fail("unsupported version " + header[1]);
    cert.instance = readGraphHead(lines);
    const GraphInstance& g = cert.instance;
    const std::int64_t n = g.n;
    const auto r = lines.number(lines.next("front", 2)[1]);
    if(r > Lines::kMaxLegs)
        lines.fail("too many points");
    for(std::int64_t i = 0; i < r; ++i)
    {
        const auto& point = lines.next("", 2);
        cert.front.push_back({lines.number(point[0]), lines.number(point[1])});
    }
    std::int64_t totalLegs = 0;
    for(std::int64_t i = 0; i < r; ++i)
    {
        const auto& planHead = lines.next("plan", 3);
        if(lines.number(planHead[1]) != i + 1)
            lines.fail("plans must be listed in order");
        const auto planes = lines.number(planHead[2]);
        if(planes != g.p)
            lines.fail("plan " + std::to_string(i + 1) + " has " + std::to_string(planes) + " planes, the instance " + std::to_string(g.p));
        Plan plan;
        for(std::int64_t k = 0; k < planes; ++k)
        {
            const auto& planeHead = lines.next("plane", 3);
            if(lines.number(planeHead[1]) != k + 1)
                lines.fail("planes must be listed in order");
            const auto count = lines.number(planeHead[2]);
            totalLegs += count;
            if(totalLegs > Lines::kMaxLegs)
                lines.fail("more than 10^7 legs");
            std::vector<Leg> legs;
            for(std::int64_t l = 0; l < count; ++l)
            {
                const auto& leg = lines.next("", 5);
                std::int64_t v[5];
                for(std::size_t j = 0; j < 5; ++j)
                    v[j] = lines.number(leg[j]);
                for(std::size_t j = 0; j < 2; ++j)
                    if(v[j] > n + 1)
                        lines.fail("unknown location " + std::to_string(v[j]));
                if(v[4] > g.t)
                    lines.fail("unknown passenger " + std::to_string(v[4]));
                legs.push_back({static_cast<int>(v[0]), static_cast<int>(v[1]), v[2], v[3], static_cast<int>(v[4]) - 1});
            }
            plan.planes.push_back(std::move(legs));
        }
        cert.plans.push_back(std::move(plan));
    }
    // A whole tree on the rest of a line, after `skip` tokens.
    const auto tree = [&](const std::vector<std::string>& tokens, std::size_t skip) {
        if(tokens.size() <= skip)
            lines.fail("a bound lists a tree");
        std::size_t pos = skip;
        SplitTree node = detail::readSplitTree(lines, tokens, pos, n, 0, detail::PricePairs::Any);
        if(pos != tokens.size())
            lines.fail("unexpected values after a tree");
        return node;
    };
    cert.fastest = tree(lines.next("fastest", Lines::kAny), 1);
    const auto gaps = lines.number(lines.next("lower-bounds", 2)[1]);
    if(gaps > Lines::kMaxLegs)
        lines.fail("too many lower bounds");
    for(std::int64_t i = 0; i < gaps; ++i)
    {
        const auto& gap = lines.next("", Lines::kAny);
        if(lines.number(gap[0]) != i + 1)
            lines.fail("lower bounds must be listed in order");
        cert.gaps.push_back(tree(gap, 1));
    }
    cert.floor = tree(lines.next("floor", Lines::kAny), 1);
    lines.next("end", 1);
    if(!lines.done())
        throw std::runtime_error("certificate: content after 'end'");
    return cert;
}

// ---------------------------------------------------------------------------
// The simulation (planOKDur)
// ---------------------------------------------------------------------------

PlanCheck checkGraphPlan(const GraphInstance& g, const Plan& plan)
{
    PlanCheck out;
    const int L = g.n + 2;
    const auto fail = [&](std::string why) {
        out = PlanCheck{};
        out.error = std::move(why);
        return out;
    };
    // The duration of the first flight listed for a pair, -1 for none.
    std::vector<Time> dur(at(L) * at(L), -1);
    for(auto it = g.flights.rbegin(); it != g.flights.rend(); ++it)
        if(it->from >= 0 && it->from < L && it->to >= 0 && it->to < L)
            dur[at(it->from) * at(L) + at(it->to)] = it->duration;
    if(plan.planes.size() != at(g.p))
        return fail("the plan has " + std::to_string(plan.planes.size()) + " planes, the instance " + std::to_string(g.p));
    Cost cost = 0;
    Time makespan = 0;
    for(std::size_t k = 0; k < plan.planes.size(); ++k)
    {
        const auto& legs = plan.planes[k];
        const std::string plane = "plane " + std::to_string(k + 1);
        int where = 0;
        Time when = 0;
        for(std::size_t l = 0; l < legs.size(); ++l)
        {
            const Leg& leg = legs[l];
            const std::string name = plane + ", leg " + std::to_string(l + 1);
            if(leg.from < 0 || leg.from >= L || leg.to < 0 || leg.to >= L)
                return fail(name + " names a location outside 0.." + std::to_string(L - 1));
            const Time d = dur[at(leg.from) * at(L) + at(leg.to)];
            if(d < 0)
                return fail(name + ": " + pairName(leg.from, leg.to) + " is not a flight of the graph");
            if(leg.arrive != leg.depart + d)
                return fail(name + ": the flight " + pairName(leg.from, leg.to) + " lasts " + std::to_string(d) + ", not " +
                            std::to_string(leg.arrive - leg.depart));
            if(leg.from != where)
                return fail(name + " leaves " + std::to_string(leg.from) + ", but the plane is in " + std::to_string(where));
            if(leg.depart < when)
                return fail(name + " leaves at " + std::to_string(leg.depart) + ", before the plane arrives at " + std::to_string(when));
            where = leg.to;
            when = leg.arrive;
            if(leg.to >= 1 && leg.to <= g.n)
                cost += g.c[at(leg.to - 1)];
        }
        if(where != g.n + 1)
            return fail(plane + " does not end in C_G");
        makespan = std::max(makespan, when);
    }
    // Every passenger, followed greedily through its legs (pickLeg and follow in Lean).
    std::vector<std::vector<Leg>> carried(at(std::max(g.t, 0)));
    for(const auto& legs : plan.planes)
        for(const Leg& leg : legs)
            if(leg.passenger >= 0)
            {
                if(leg.passenger >= g.t)
                    return fail("a leg carries passenger " + std::to_string(leg.passenger + 1) + ", not one of 1.." + std::to_string(g.t));
                carried[at(leg.passenger)].push_back(leg);
            }
    for(int pi = 0; pi < g.t; ++pi)
    {
        auto legs = carried[at(pi)];
        int where = 0;
        Time when = 0;
        while(!legs.empty())
        {
            std::size_t best = legs.size();
            for(std::size_t j = 0; j < legs.size(); ++j)
            {
                const Leg& leg = legs[j];
                if(leg.from != where || leg.depart < when)
                    continue;
                if(best == legs.size() || leg.depart < legs[best].depart || (leg.depart == legs[best].depart && leg.arrive < legs[best].arrive))
                    best = j;
            }
            if(best == legs.size())
                return fail("passenger " + std::to_string(pi + 1) + " cannot follow its legs from C_I to C_G");
            where = legs[best].to;
            when = legs[best].arrive;
            legs.erase(legs.begin() + static_cast<std::ptrdiff_t>(best));
        }
        if(where != g.n + 1)
            return fail("passenger " + std::to_string(pi + 1) + " does not end in C_G");
    }
    out.ok = true;
    out.cost = cost;
    out.makespan = makespan;
    return out;
}

// ---------------------------------------------------------------------------
// The bounds of the trees (gLeafBound, gTreeBound)
// ---------------------------------------------------------------------------

namespace
{
using LandRange = LandingRange;

struct WFlight
{
    int from = 0, to = 0;
    Time duration = 0;
    Wide price = 0;
};

class TreeEvaluator
{
public:
    TreeEvaluator(const GraphInstance& g, std::optional<Time> level, bool costs)
        : g_(g)
        , level_(level)
        , costs_(costs)
        , L_(g.n + 2)
    {
        // The flights of the graph by increasing (from, to), the first listed for a pair
        // (gFlightList over graphOfFlights).
        std::vector<char> seen(at(L_) * at(L_), 0);
        for(const GraphFlight& f : g.flights)
        {
            if(f.from < 0 || f.from >= L_ || f.to < 0 || f.to >= L_)
                continue;
            char& s = seen[at(f.from) * at(L_) + at(f.to)];
            if(s)
                continue;
            s = 1;
            flights_.push_back({f.from, f.to, f.duration, 0});
        }
        std::ranges::sort(flights_, [](const WFlight& a, const WFlight& b) { return std::pair(a.from, a.to) < std::pair(b.from, b.to); });
    }

    GraphTreeBound run(const SplitTree& tree, const std::vector<LandRange>* start, const std::vector<LandRange>* flightStart)
    {
        GraphTreeBound out;
        std::vector<LandRange> box = start && start->size() == at(g_.n) ? *start : std::vector<LandRange>(at(g_.n));
        fbox_ = flightStart && flightStart->size() == at(L_) * at(L_) ? *flightStart : std::vector<LandRange>(at(L_) * at(L_));
        out.bound = clampCost(node(tree, box, out));
        return out;
    }

private:
    Wide node(const SplitTree& t, std::vector<LandRange>& box, GraphTreeBound& out)
    {
        if(!t.leaf && t.flight)
        {
            // A branch on the number of flights from `from` to `to` (gTreeBoundF, FlightBox).
            if(t.from < 0 || t.from >= L_ || t.to < 0 || t.to >= L_ || t.children.size() != 2)
            {
                ++out.leaves;
                return failed(out, "a flight split names a location outside 0.." + std::to_string(L_ - 1));
            }
            LandRange& range = fbox_[at(t.from) * at(L_) + at(t.to)];
            const LandRange saved = range;
            range.hi = saved.hi < 0 ? t.k : std::min(saved.hi, t.k);
            const Wide low = node(t.children[0], box, out);
            fbox_[at(t.from) * at(L_) + at(t.to)] = {std::max(saved.lo, t.k + 1), saved.hi};
            const Wide high = node(t.children[1], box, out);
            fbox_[at(t.from) * at(L_) + at(t.to)] = saved;
            return std::min(low, high);
        }
        if(!t.leaf)
        {
            if(t.city < 0 || t.city >= g_.n || t.children.size() != 2)
            {
                ++out.leaves;
                return failed(out, "a branch names a city outside 1.." + std::to_string(g_.n));
            }
            const LandRange saved = box[at(t.city)];
            box[at(t.city)].hi = saved.hi < 0 ? t.k : std::min(saved.hi, t.k);
            const Wide low = node(t.children[0], box, out);
            box[at(t.city)] = {std::max(saved.lo, t.k + 1), saved.hi};
            const Wide high = node(t.children[1], box, out);
            box[at(t.city)] = saved;
            return std::min(low, high);
        }
        ++out.leaves;
        return leaf(t, box, out);
    }

    Wide failed(GraphTreeBound& out, std::string why)
    {
        if(out.failed++ == 0)
            out.firstFailure = "case " + std::to_string(out.leaves) + ": " + std::move(why);
        return 0;
    }

    Wide leaf(const SplitTree& t, const std::vector<LandRange>& box, GraphTreeBound& out)
    {
        const int n = g_.n;
        // Prices by pair (priceArray: a pair not listed has price 0), charges by city (chargeFn).
        std::vector<Wide> mu(at(L_) * at(L_), 0);
        for(const FlightPrice& f : t.prices)
            if(f.from >= 0 && f.from < L_ && f.to >= 0 && f.to < L_)
                mu[at(f.from) * at(L_) + at(f.to)] = f.price;
        std::vector<Wide> ch(at(n), 0);
        std::vector<char> charged(at(n), 0);
        for(const auto& [city, value] : t.charges)
            if(city >= 0 && city < n && !charged[at(city)])
            {
                charged[at(city)] = 1;
                ch[at(city)] = value;
            }
        for(WFlight& f : flights_)
            f.price = mu[at(f.from) * at(L_) + at(f.to)];
        // The charges of the flights of an `fleaf` (flightCharge: the entries that name a flight
        // add up), and their correction with the ends of their ranges (fboxEnd).
        std::vector<Wide> fch(at(L_) * at(L_), 0);
        Wide fcorrection = 0;
        if(t.flight)
            for(const FlightPrice& e : t.fcharges)
            {
                if(e.from < 0 || e.from >= L_ || e.to < 0 || e.to >= L_)
                    return failed(out, "a flight charge names a location outside 0.." + std::to_string(L_ - 1));
                const LandRange& range = fbox_[at(e.from) * at(L_) + at(e.to)];
                if(e.price > 0 && range.hi < 0)
                    return failed(out, "the charge of the flight " + pairName(e.from, e.to) +
                                           " is positive and its case has no largest number of flights");
                fch[at(e.from) * at(L_) + at(e.to)] += e.price;
                fcorrection += Wide{e.price} * Wide{e.price >= 0 ? std::max<std::int64_t>(range.hi, 0) : range.lo};
            }

        // The route bound: n + 2 rounds of Bellman-Ford over the prices; an unreached location
        // gets the largest value of the table (potMax).
        std::vector<Wide> rho = potentials([](const WFlight& f) { return f.price; });
        Wide far = 0;
        for(Wide v : rho)
            if(v != kTopW)
                far = std::max(far, v);
        for(Wide& v : rho)
            if(v == kTopW)
                v = far;
        if(t.q <= 0)
            return failed(out, "the denominator q is 0");
        if(rho[0] > 0)
            return failed(out, "the route bound is positive at C_I");
        for(const WFlight& f : flights_)
            if(rho[at(f.to)] > rho[at(f.from)] + f.price)
                return failed(out, "the route bound fails along the flight " + pairName(f.from, f.to));
        for(int x = 0; x < n; ++x)
            if(ch[at(x)] > 0 && box[at(x)].hi < 0)
                return failed(out, "the charge of city " + std::to_string(x + 1) + " is positive and its case has no largest number of landings");

        // The weights q c(b) - mu(a, b) + ch(b) (landWeight).
        const Wide q = t.q;
        std::vector<Wide> w(flights_.size());
        for(std::size_t k = 0; k < flights_.size(); ++k)
        {
            const WFlight& f = flights_[k];
            const bool city = f.to >= 1 && f.to <= n;
            w[k] = (costs_ && city ? q * Wide{g_.c[at(f.to - 1)]} : Wide{0}) - f.price + (city ? ch[at(f.to - 1)] : Wide{0}) +
                   fch[at(f.from) * at(L_) + at(f.to)];
        }
        Wide end = 0;
        if(level_)
        {
            const auto v = walkEnd(*level_, w);
            if(!v)
                return failed(out, walkFailure_);
            end = *v;
        }
        else
        {
            std::vector<Wide> V = potentials([&](const WFlight& f) { return w[at(&f - flights_.data())]; });
            if(!leTop(V[0], 0))
                return failed(out, "the walk bound without time is positive at C_I");
            for(std::size_t k = 0; k < flights_.size(); ++k)
                if(!leTop(V[at(flights_[k].to)], addTop(V[at(flights_[k].from)], w[k])))
                    return failed(out, "the walk bound without time fails along the flight " + pairName(flights_[k].from, flights_[k].to));
            end = V[at(n + 1)];
        }
        if(end == kTopW)
            return kTopW;
        Wide correction = 0;
        for(int x = 0; x < n; ++x)
        {
            const Wide e = ch[at(x)] >= 0 ? Wide{std::max<std::int64_t>(box[at(x)].hi, 0)} : Wide{box[at(x)].lo};
            correction += ch[at(x)] * e;
        }
        const Wide value = Wide{g_.p} * end + Wide{g_.t} * rho[at(n + 1)] - correction - fcorrection;
        return std::max<Wide>(0, floorDiv(value + q - 1, q));
    }

    /// n + 2 rounds of Bellman-Ford from C_I over the flights (gPotTable).
    template<class Weight>
    std::vector<Wide> potentials(Weight weight) const
    {
        std::vector<Wide> row(at(L_), kTopW);
        row[0] = 0;
        for(int round = 0; round < L_; ++round)
        {
            bool changed = false;
            for(const WFlight& f : flights_)
            {
                if(row[at(f.from)] == kTopW)
                    continue;
                const Wide cand = row[at(f.from)] + weight(f);
                if(cand < row[at(f.to)])
                {
                    row[at(f.to)] = cand;
                    changed = true;
                }
            }
            if(!changed)
                break;
        }
        return row;
    }

    /// The walk bound at the level M by dynamic programming over the times 0..M (gWalkTable),
    /// checked (gWalkBoundOK): its value at (M, C_G), or nothing if a check fails.
    std::optional<Wide> walkEnd(Time M, const std::vector<Wide>& w)
    {
        if(M < 0 || static_cast<std::uint64_t>(M) + 1 > (std::uint64_t{1} << 28) / static_cast<std::uint64_t>(L_))
            throw std::runtime_error("the level " + std::to_string(M) + " is too large for this checker");
        std::vector<Wide> V((at(M) + 1) * at(L_), kTopW);
        const auto cell = [&](Time tau, int x) -> Wide& { return V[at(tau) * at(L_) + at(x)]; };
        const auto relax = [&](Wide from, Wide weight, Wide& to) {
            if(from == kTopW)
                return false;
            if(from + weight < to)
            {
                to = from + weight;
                return true;
            }
            return false;
        };
        for(Time tau = 0; tau <= M; ++tau)
        {
            if(tau == 0)
                cell(0, 0) = 0;
            else
                for(int x = 0; x < L_; ++x)
                    cell(tau, x) = cell(tau - 1, x);
            for(std::size_t k = 0; k < flights_.size(); ++k)
                if(flights_[k].duration > 0 && flights_[k].duration <= tau)
                    relax(cell(tau - flights_[k].duration, flights_[k].from), w[k], cell(tau, flights_[k].to));
            for(int round = 0; round < L_; ++round)
            {
                bool changed = false;
                for(std::size_t k = 0; k < flights_.size(); ++k)
                    if(flights_[k].duration == 0)
                        changed = relax(cell(tau, flights_[k].from), w[k], cell(tau, flights_[k].to)) || changed;
                if(!changed)
                    break;
            }
        }
        if(!leTop(cell(0, 0), 0))
        {
            walkFailure_ = "the walk bound is positive at C_I at time 0";
            return std::nullopt;
        }
        for(Time tau = 0; tau < M; ++tau)
            for(int x = 0; x < L_; ++x)
                if(!leTop(cell(tau + 1, x), cell(tau, x)))
                {
                    walkFailure_ = "the walk bound increases by waiting at location " + std::to_string(x) + ", time " + std::to_string(tau);
                    return std::nullopt;
                }
        for(std::size_t k = 0; k < flights_.size(); ++k)
        {
            const WFlight& f = flights_[k];
            for(Time tau = 0; tau + f.duration <= M; ++tau)
                if(!leTop(cell(tau + f.duration, f.to), addTop(cell(tau, f.from), w[k])))
                {
                    walkFailure_ = "the walk bound fails along the flight " + pairName(f.from, f.to) + " leaving at time " + std::to_string(tau);
                    return std::nullopt;
                }
        }
        return cell(M, g_.n + 1);
    }

    const GraphInstance& g_;
    std::optional<Time> level_;
    bool costs_;
    int L_;
    std::vector<WFlight> flights_;
    std::vector<LandRange> fbox_; ///< the box on the flights, by from * (n + 2) + to
    std::string walkFailure_;
};

std::string showBound(Cost b) { return isInf(b) ? std::string("∞") : std::to_string(b); }
} // namespace

GraphTreeBound graphTreeBound(const GraphInstance& instance, std::optional<Time> level, const SplitTree& tree, bool costs,
                              const std::vector<LandingRange>* box, const std::vector<LandingRange>* flightBox)
{
    TreeEvaluator evaluator(instance, level, costs);
    return evaluator.run(tree, box, flightBox);
}

GraphCertificateCheck checkGraphCertificate(const GraphCertificate& cert)
{
    GraphCertificateCheck report;
    const auto fail = [&](std::string why) { report.errors.push_back(std::move(why)); };
    const GraphInstance& g = cert.instance;
    const Front& front = cert.front;
    try
    {
        // The header (headerOK).
        if(g.p < 1)
            fail("the header needs at least one plane (p >= 1)");
        if(g.c.size() != at(g.n))
            fail("c lists one landing cost per city");
        std::vector<std::pair<int, int>> pairs;
        for(const GraphFlight& f : g.flights)
        {
            if(f.from > g.n + 1 || f.to > g.n + 1 || f.from < 0 || f.to < 0)
                fail("the flight " + pairName(f.from, f.to) + " names a location outside 0.." + std::to_string(g.n + 1));
            pairs.emplace_back(f.from, f.to);
        }
        std::ranges::sort(pairs);
        if(const auto it = std::ranges::adjacent_find(pairs); it != pairs.end())
            fail("the flight " + pairName(it->first, it->second) + " is listed twice");
        if(cert.plans.size() != front.size())
            fail("one plan per point is required");
        if(front.empty())
            fail("the front is empty");
        for(std::size_t i = 0; i + 1 < front.size(); ++i)
            if(!(front[i].makespan < front[i + 1].makespan && front[i + 1].cost < front[i].cost))
            {
                fail("the points are not strictly increasing in makespan and decreasing in cost");
                break;
            }
        // The plans (plansOK).
        for(std::size_t i = 0; i < cert.plans.size() && i < front.size(); ++i)
        {
            const PlanCheck sim = checkGraphPlan(g, cert.plans[i]);
            if(!sim.ok)
                fail("plan " + std::to_string(i + 1) + ": " + sim.error);
            else if(sim.cost != front[i].cost || sim.makespan != front[i].makespan)
                fail("plan " + std::to_string(i + 1) + " has cost " + std::to_string(sim.cost) + " and makespan " + std::to_string(sim.makespan) +
                     ", not " + std::to_string(front[i].cost) + " and " + std::to_string(front[i].makespan));
        }
        if(g.p < 1 || front.empty())
            return report;
        const auto because = [](const GraphTreeBound& b) {
            return b.failed > 0 ? " (" + std::to_string(b.failed) + " case(s) give no bound; " + b.firstFailure + ")" : std::string();
        };
        // The fastest point (fastestOK).
        if(front.front().makespan > 0)
        {
            const GraphTreeBound b = graphTreeBound(g, front.front().makespan - 1, cert.fastest, false);
            report.cases += at(b.leaves);
            if(b.bound < 1)
                fail("fastest point: the tree does not rule out plans of makespan at most " + std::to_string(front.front().makespan - 1) + because(b));
        }
        // The gaps (gapsOK).
        if(cert.gaps.size() + 1 != front.size())
            fail("one lower bound per gap is required");
        else
            for(std::size_t i = 0; i < cert.gaps.size(); ++i)
            {
                const Time M = front[i + 1].makespan;
                Cost bound = 0;
                GraphTreeBound b;
                if(M > 0)
                {
                    b = graphTreeBound(g, M - 1, cert.gaps[i], true);
                    report.cases += at(b.leaves);
                    bound = b.bound;
                }
                if(bound < front[i].cost)
                    fail("gap " + std::to_string(i + 1) + ": the bound " + showBound(bound) + " is below the cost " + std::to_string(front[i].cost) +
                         because(b));
            }
        // The cost floor (floorOK).
        const GraphTreeBound b = graphTreeBound(g, std::nullopt, cert.floor, true);
        report.cases += at(b.leaves);
        if(b.bound < front.back().cost)
            fail("floor: the bound without time " + showBound(b.bound) + " is below the cost " + std::to_string(front.back().cost) + because(b));
    }
    catch(const std::runtime_error& e)
    {
        fail(e.what());
    }
    report.ok = report.errors.empty();
    return report;
}
} // namespace zeno
