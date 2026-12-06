#include <zeno/flights.hpp>

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>

namespace zeno
{
namespace
{
/// Sorts a[lo, hi) and returns its number of inversions, the pairs i < j
/// with a[i] > a[j] (merge sort).
std::int64_t sortCountingInversions(std::vector<Time>& a, std::vector<Time>& buffer, std::size_t lo, std::size_t hi)
{
    if(hi - lo < 2)
        return 0;
    const std::size_t mid = lo + (hi - lo) / 2;
    std::int64_t count = sortCountingInversions(a, buffer, lo, mid) + sortCountingInversions(a, buffer, mid, hi);
    std::size_t i = lo, j = mid, k = lo;
    while(i < mid && j < hi)
        if(a[j] < a[i])
        {
            count += static_cast<std::int64_t>(mid - i); // a[i], ..., a[mid - 1] all exceed a[j]
            buffer[k++] = a[j++];
        }
        else
            buffer[k++] = a[i++];
    while(i < mid)
        buffer[k++] = a[i++];
    while(j < hi)
        buffer[k++] = a[j++];
    std::copy(buffer.begin() + static_cast<std::ptrdiff_t>(lo), buffer.begin() + static_cast<std::ptrdiff_t>(hi),
              a.begin() + static_cast<std::ptrdiff_t>(lo));
    return count;
}
} // namespace

Alignment checkAlignment(const std::vector<Time>& d, const std::vector<Time>& dbar)
{
    const std::size_t n = d.size();
    // Cities by increasing d, then dbar. A pair is crossed exactly when the
    // later city has the smaller dbar: cities with the same d are in
    // increasing dbar, so such a pair has different d.
    std::vector<int> order(n);
    for(std::size_t i = 0; i < n; ++i)
        order[i] = static_cast<int>(i);
    const auto at = [](int v) { return static_cast<std::size_t>(v); };
    std::ranges::sort(order, [&](int a, int b) { return d[at(a)] != d[at(b)] ? d[at(a)] < d[at(b)] : dbar[at(a)] < dbar[at(b)]; });
    Alignment out;
    // The witness: the first city whose dbar is below the largest dbar seen
    // before it.
    int top = -1;
    for(int city : order)
    {
        if(top >= 0 && dbar[at(city)] < dbar[at(top)])
        {
            out.x = top;
            out.y = city;
            break;
        }
        if(top < 0 || dbar[at(city)] > dbar[at(top)])
            top = city;
    }
    std::vector<Time> sequence(n), buffer(n);
    for(std::size_t i = 0; i < n; ++i)
        sequence[i] = dbar[at(order[i])];
    out.crossedPairs = sortCountingInversions(sequence, buffer, 0, n);
    out.aligned = out.crossedPairs == 0;
    return out;
}

FlightAssumptions checkFlights(const Instance& in)
{
    const int n = in.n(), goal = n + 1;
    const auto at = [](int v) { return static_cast<std::size_t>(v); };
    const auto gap = [](Time a, Time b) { return a > b ? a - b : b - a; };
    FlightAssumptions out;
    out.a1 = in.symmetric();
    out.a1ns = true;
    out.hubTriangles = true;
    out.alignment = checkAlignment(in.d, in.dbar);
    for(int i = 0; i < n; ++i)
        for(int j = i + 1; j < n; ++j)
        {
            const Time dij = in.centralFlight(i, j);
            const Time west = in.d[at(i)] + in.d[at(j)], east = in.dbar[at(i)] + in.dbar[at(j)];
            out.a1 = out.a1 && dij >= west;
            out.a1ns = out.a1ns && dij >= std::min(west, east);
            if(out.hubTriangles && dij < std::max(gap(in.d[at(i)], in.d[at(j)]), gap(in.dbar[at(i)], in.dbar[at(j)])))
            {
                out.hubTriangles = false;
                out.shortI = i;
                out.shortJ = j;
            }
        }

    // Locations 0 = C_I, 1..n the central cities, n + 1 = C_G. Every pair but
    // C_I - C_G has a flight, so the triangles are the triples without both hubs.
    const auto dur = [&](int a, int b) -> Time {
        if(a > b)
            std::swap(a, b);
        if(a == 0)
            return in.d[at(b - 1)];
        if(b == goal)
            return in.dbar[at(a - 1)];
        return in.centralFlight(a - 1, b - 1);
    };
    const auto hubs = [&](int a, int b) { return (a == 0 && b == goal) || (a == goal && b == 0); };
    out.triangle = true;
    for(int a = 0; a <= goal && out.triangle; ++a)
        for(int b = a + 1; b <= goal && out.triangle; ++b)
        {
            if(hubs(a, b))
                continue;
            const Time ab = dur(a, b);
            for(int x = 0; x <= goal; ++x)
                if(x != a && x != b && !hubs(a, x) && !hubs(x, b) && ab > dur(a, x) + dur(x, b))
                {
                    out.triangle = false;
                    break;
                }
        }
    return out;
}

Time workBoundOf(Time phi, int t, int p)
{
    const Time segments = 2 * static_cast<Time>(t) - p;
    return (segments * phi + p - 1) / p;
}

WorkBound workBound(const Instance& in)
{
    const int n = in.n();
    const auto at = [](int v) { return static_cast<std::size_t>(v); };
    // Shortest routes from C_I to every central city (Dijkstra on the complete
    // graph of the cities). A route through C_G is at least as long as the
    // shortest route to C_G, so it cannot shorten a capped distance.
    std::vector<Time> distance = in.d;
    std::vector<char> done(at(n), 0);
    for(int round = 0; round < n; ++round)
    {
        int next = -1;
        for(int i = 0; i < n; ++i)
            if(!done[at(i)] && (next < 0 || distance[at(i)] < distance[at(next)]))
                next = i;
        done[at(next)] = 1;
        for(int j = 0; j < n; ++j)
            if(!done[at(j)])
                distance[at(j)] = std::min(distance[at(j)], distance[at(next)] + in.centralFlight(next, j));
    }
    WorkBound out;
    out.phi = out.hubPhi = std::numeric_limits<Time>::max();
    for(int i = 0; i < n; ++i)
    {
        out.phi = std::min(out.phi, distance[at(i)] + in.dbar[at(i)]);
        out.hubPhi = std::min(out.hubPhi, in.d[at(i)] + in.dbar[at(i)]);
    }
    out.potential.resize(at(n));
    for(int i = 0; i < n; ++i)
        out.potential[at(i)] = std::min(distance[at(i)], out.phi);

    // The hypotheses of Proposition 3.7 on this potential: it changes by at
    // most the duration of the flight between C_I and i, between i and C_G,
    // and between i and j. The bound rests on this check, not on the search above.
    const auto& phi = out.potential;
    const auto fail = [] { throw std::logic_error("workBound: the shortest-route potential fails the conditions of Proposition 3.7"); };
    for(int i = 0; i < n; ++i)
    {
        if(phi[at(i)] < 0 || phi[at(i)] > in.d[at(i)] || out.phi > phi[at(i)] + in.dbar[at(i)] || phi[at(i)] > out.phi + in.dbar[at(i)])
            fail();
        for(int j = i + 1; j < n; ++j)
        {
            const Time flight = in.centralFlight(i, j);
            if(phi[at(i)] > phi[at(j)] + flight || phi[at(j)] > phi[at(i)] + flight)
                fail();
        }
    }
    if(out.phi < 0 || out.phi > out.hubPhi)
        fail();
    out.bound = workBoundOf(out.phi, in.t, in.p);
    out.hubBound = workBoundOf(out.hubPhi, in.t, in.p);
    return out;
}
} // namespace zeno

// ---------------------------------------------------------------------------
// The price bound (Proposition 3.8)
// ---------------------------------------------------------------------------

namespace zeno
{
namespace
{
constexpr std::int64_t kTop = std::numeric_limits<std::int64_t>::max(); // "no walk": +infinity

/// a + b, or false on overflow.
bool addChecked(std::int64_t a, std::int64_t b, std::int64_t& out) { return !__builtin_add_overflow(a, b, &out); }
bool mulChecked(std::int64_t a, std::int64_t b, std::int64_t& out) { return !__builtin_mul_overflow(a, b, &out); }

/// x <= y in Z with top, top being kTop.
bool leTop(std::int64_t x, std::int64_t y) { return y == kTop || (x != kTop && x <= y); }

/// ceil(a / q) for q >= 1, rounding towards +infinity.
std::int64_t ceilDiv(std::int64_t a, std::int64_t q)
{
    const std::int64_t quotient = a / q, remainder = a % q;
    return remainder > 0 ? quotient + 1 : quotient;
}

/// The landing cost of a location: c of a city, 0 at a hub.
std::int64_t landing(const Instance& in, int loc) { return loc >= 1 && loc <= in.n() ? in.c[static_cast<std::size_t>(loc - 1)] : 0; }
} // namespace

std::vector<PriceFlight> triLowerFlights(const Instance& in)
{
    const int n = in.n(), goal = n + 1;
    const auto at = [](int v) { return static_cast<std::size_t>(v); };
    const auto gap = [](Time a, Time b) { return a > b ? a - b : b - a; };
    const auto hub = [&](int loc) { return loc == 0 || loc == goal; };
    std::vector<PriceFlight> out;
    for(int a = 0; a <= goal; ++a)
        for(int b = 0; b <= goal; ++b)
        {
            if(hub(a) && hub(b))
                continue; // no flight between the hubs, nor from a hub to itself
            Time duration = 0;
            if(a == 0)
                duration = in.d[at(b - 1)];
            else if(b == 0)
                duration = in.d[at(a - 1)];
            else if(a == goal)
                duration = in.dbar[at(b - 1)];
            else if(b == goal)
                duration = in.dbar[at(a - 1)];
            else
                duration = std::max(gap(in.d[at(a - 1)], in.d[at(b - 1)]), gap(in.dbar[at(a - 1)], in.dbar[at(b - 1)]));
            out.push_back({a, b, duration});
        }
    return out;
}

std::vector<PriceFlight> listedFlights(const Instance& in, const std::vector<CentralEntry>& listed)
{
    std::vector<PriceFlight> out = triLowerFlights(in);
    if(listed.empty())
        return out;
    const int n = in.n();
    for(PriceFlight& f : out)
    {
        if(f.from < 1 || f.from > n || f.to < 1 || f.to > n || f.from == f.to)
            continue;
        const int a = f.from - 1, b = f.to - 1;
        for(const CentralEntry& e : listed)
            if((e.i == a && e.j == b) || (e.i == b && e.j == a))
            {
                f.duration = e.duration;
                break;
            }
    }
    return out;
}

std::vector<CentralEntry> centralTable(const Instance& in)
{
    std::vector<CentralEntry> out;
    for(int i = 0; i < in.n(); ++i)
        for(int j = i + 1; j < in.n(); ++j)
            out.push_back({i, j, in.centralFlight(i, j)});
    return out;
}

PriceEvaluation evaluatePrice(const Instance& in, const PriceProof& proof, bool costs, const std::vector<CentralEntry>& central,
                              const std::vector<std::int64_t>* charge, const std::vector<FlightPrice>* flightCharge)
{
    PriceEvaluation out;
    const int n = in.n(), L = n + 2, goal = n + 1;
    const auto at = [](std::int64_t v) { return static_cast<std::size_t>(v); };
    const auto fail = [&](std::string why) {
        out = PriceEvaluation{};
        out.error = std::move(why);
        return out;
    };
    if(proof.q < 1)
        return fail("the denominator q must be at least 1");
    if(proof.level < 0)
        return fail("the level must be non-negative");
    const Time M = proof.level;
    if(static_cast<std::uint64_t>(M) + 1 > (std::uint64_t{1} << 31) / static_cast<std::uint64_t>(L))
        return fail("the level is too large for this checker");
    // Prices, by flight. A pair of hubs is not a flight.
    std::vector<std::int64_t> mu(at(L) * at(L), 0);
    std::vector<char> listed(at(L) * at(L), 0);
    for(const FlightPrice& f : proof.prices)
    {
        if(f.from < 0 || f.from > goal || f.to < 0 || f.to > goal)
            return fail("a price names a location outside 0.." + std::to_string(goal));
        if((f.from == 0 || f.from == goal) && (f.to == 0 || f.to == goal))
            return fail("a price names " + std::to_string(f.from) + " -> " + std::to_string(f.to) + ", which is not a flight");
        if(f.price < 0)
            return fail("prices must be non-negative");
        const std::size_t k = at(f.from) * at(L) + at(f.to);
        if(listed[k])
            return fail("the flight " + std::to_string(f.from) + " -> " + std::to_string(f.to) + " has two prices");
        listed[k] = 1;
        mu[k] = f.price;
    }
    for(const CentralEntry& e : central)
        if(e.duration < 0)
            return fail("a listed central flight has a negative duration");
    std::vector<PriceFlight> flights = listedFlights(in, central);
    // A flight longer than the level never lands within it: any such duration gives the same
    // inequalities, and M + 1 keeps the sums below in range whatever a certificate lists.
    for(PriceFlight& f : flights)
        f.duration = std::min<Time>(f.duration, M + 1);
    std::vector<std::int64_t> w(flights.size());
    for(std::size_t k = 0; k < flights.size(); ++k)
    {
        const auto& f = flights[k];
        std::int64_t qc = 0;
        if(costs && !mulChecked(proof.q, landing(in, f.to), qc))
            return fail("the price bound overflows 64-bit arithmetic");
        if(!addChecked(qc, -mu[at(f.from) * at(L) + at(f.to)], w[k]))
            return fail("the price bound overflows 64-bit arithmetic");
        // The charge on the landings of a city (Proposition 8.14).
        if(charge && f.to >= 1 && f.to <= n && at(f.to - 1) < charge->size() && !addChecked(w[k], (*charge)[at(f.to - 1)], w[k]))
            return fail("the price bound overflows 64-bit arithmetic");
        // The charges of the flights (Proposition 8.19).
        if(flightCharge)
            for(const FlightPrice& e : *flightCharge)
                if(e.from == f.from && e.to == f.to && !addChecked(w[k], e.price, w[k]))
                    return fail("the price bound overflows 64-bit arithmetic");
    }

    // V by dynamic programming over the times 0..M.
    std::vector<std::int64_t> V((at(M) + 1) * at(L), kTop);
    const auto cell = [&](Time tau, int x) -> std::int64_t& { return V[at(tau) * at(L) + at(x)]; };
    bool overflow = false;
    const auto relax = [&](std::int64_t from, std::int64_t weight, std::int64_t& to) {
        if(from == kTop)
            return false;
        std::int64_t candidate = 0;
        if(!addChecked(from, weight, candidate) || candidate == kTop)
        {
            overflow = true;
            return false;
        }
        if(candidate < to)
        {
            to = candidate;
            return true;
        }
        return false;
    };
    for(Time tau = 0; tau <= M; ++tau)
    {
        if(tau == 0)
            cell(0, 0) = 0;
        else
            for(int x = 0; x < L; ++x)
                cell(tau, x) = cell(tau - 1, x); // waiting
        for(std::size_t k = 0; k < flights.size(); ++k)
            if(flights[k].duration > 0 && flights[k].duration <= tau)
                relax(cell(tau - flights[k].duration, flights[k].from), w[k], cell(tau, flights[k].to));
        for(int round = 0; round < L; ++round)
        {
            bool changed = false;
            for(std::size_t k = 0; k < flights.size(); ++k)
                if(flights[k].duration == 0)
                    changed = relax(cell(tau, flights[k].from), w[k], cell(tau, flights[k].to)) || changed;
            if(!changed)
                break;
        }
    }
    // rho by Bellman-Ford: the least price of a route from C_I.
    std::vector<std::int64_t> rho(at(L), kTop);
    rho[0] = 0;
    for(int round = 0; round < L; ++round)
    {
        bool changed = false;
        for(const PriceFlight& f : flights)
            changed = relax(rho[at(f.from)], mu[at(f.from) * at(L) + at(f.to)], rho[at(f.to)]) || changed;
        if(!changed)
            break;
    }
    if(overflow)
        return fail("the price bound overflows 64-bit arithmetic");
    // A location no route reaches gets 0, as in the Lean checker; every location is reached when n >= 1.
    for(auto& r : rho)
        if(r == kTop)
            r = 0;

    // The inequalities of Network.IsWalkBound and Network.IsRouteBound, one at a time.
    if(!leTop(cell(0, 0), 0))
        return fail("the walk bound is positive at C_I at time 0");
    for(Time tau = 0; tau < M; ++tau)
        for(int x = 0; x < L; ++x)
            if(!leTop(cell(tau + 1, x), cell(tau, x)))
                return fail("the walk bound increases by waiting at location " + std::to_string(x) + ", time " + std::to_string(tau));
    for(std::size_t k = 0; k < flights.size(); ++k)
    {
        const PriceFlight& f = flights[k];
        for(Time tau = 0; tau + f.duration <= M; ++tau)
        {
            const std::int64_t from = cell(tau, f.from);
            std::int64_t reach = kTop;
            if(from != kTop && (!addChecked(from, w[k], reach) || reach == kTop))
                return fail("the price bound overflows 64-bit arithmetic");
            if(!leTop(cell(tau + f.duration, f.to), reach))
                return fail("the walk bound fails along the flight " + std::to_string(f.from) + " -> " + std::to_string(f.to) + " leaving at time " +
                            std::to_string(tau));
        }
    }
    if(rho[0] > 0)
        return fail("the route bound is positive at C_I");
    for(const PriceFlight& f : flights)
    {
        std::int64_t reach = 0;
        if(!addChecked(rho[at(f.from)], mu[at(f.from) * at(L) + at(f.to)], reach))
            return fail("the price bound overflows 64-bit arithmetic");
        if(rho[at(f.to)] > reach)
            return fail("the route bound fails along the flight " + std::to_string(f.from) + " -> " + std::to_string(f.to));
    }

    // The bound.
    out.verified = true;
    out.route = rho[at(goal)];
    out.reachable = cell(M, goal) != kTop;
    if(out.reachable)
    {
        out.walk = cell(M, goal);
        std::int64_t pv = 0, tr = 0;
        if(!mulChecked(in.p, out.walk, pv) || !mulChecked(in.t, out.route, tr) || !addChecked(pv, tr, out.value))
            return fail("the price bound overflows 64-bit arithmetic");
    }
    if(costs)
        out.bound = !out.reachable ? kInfCost : std::min<Cost>(kInfCost, std::max<std::int64_t>(0, ceilDiv(out.value, proof.q)));
    else
        out.infeasible = !out.reachable || out.value > 0;
    return out;
}

namespace
{
/// A range of landings: lo <= landings, and landings <= hi when hi >= 0 (hi < 0: no upper end).
struct LandRange
{
    std::int64_t lo = 0;
    std::int64_t hi = -1;
};

void evaluateSplitNode(const Instance& in, Time level, const SplitTree& node, std::vector<LandRange>& box, std::vector<LandRange>& fbox,
                       const std::vector<CentralEntry>& listed, int depth, SplitEvaluation& out)
{
    if(!out.error.empty())
        return;
    const auto at = [](std::int64_t v) { return static_cast<std::size_t>(v); };
    const auto fail = [&](std::string why) { out.error = std::move(why); };
    out.depth = std::max(out.depth, depth);
    if(depth > 4096)
        return fail("the tree of case splits is too deep for this checker");
    const int L = in.n() + 2;
    if(!node.leaf && node.flight)
    {
        // A branch on the number of flights from `from` to `to` (Theorem 8.20).
        if(node.from < 0 || node.from >= L || node.to < 0 || node.to >= L)
            return fail("a flight split names a location outside 0.." + std::to_string(L - 1));
        if(node.k < 0 || node.k == std::numeric_limits<std::int64_t>::max())
            return fail("a branch needs a number of flights k >= 0");
        if(node.children.size() != 2)
            return fail("a branch has two cases");
        LandRange& range = fbox[at(node.from) * at(L) + at(node.to)];
        const LandRange saved = range;
        range.hi = saved.hi < 0 ? node.k : std::min(saved.hi, node.k);
        evaluateSplitNode(in, level, node.children[0], box, fbox, listed, depth + 1, out);
        fbox[at(node.from) * at(L) + at(node.to)] = {std::max(saved.lo, node.k + 1), saved.hi};
        evaluateSplitNode(in, level, node.children[1], box, fbox, listed, depth + 1, out);
        fbox[at(node.from) * at(L) + at(node.to)] = saved;
        return;
    }
    if(!node.leaf)
    {
        if(node.city < 0 || node.city >= in.n())
            return fail("a branch names a city outside 1.." + std::to_string(in.n()));
        if(node.k < 0 || node.k == std::numeric_limits<std::int64_t>::max())
            return fail("a branch needs a number of landings k >= 0");
        if(node.children.size() != 2)
            return fail("a branch has two cases");
        const LandRange saved = box[at(node.city)];
        // At most k landings in the city.
        box[at(node.city)].hi = saved.hi < 0 ? node.k : std::min(saved.hi, node.k);
        evaluateSplitNode(in, level, node.children[0], box, fbox, listed, depth + 1, out);
        // At least k + 1.
        box[at(node.city)] = {std::max(saved.lo, node.k + 1), saved.hi};
        evaluateSplitNode(in, level, node.children[1], box, fbox, listed, depth + 1, out);
        box[at(node.city)] = saved;
        return;
    }
    ++out.leaves;
    const std::string leaf = "case " + std::to_string(out.leaves) + ": ";
    std::vector<std::int64_t> charge(at(in.n()), 0);
    std::vector<char> seen(at(in.n()), 0);
    for(const auto& [city, value] : node.charges)
    {
        if(city < 0 || city >= in.n())
            return fail(leaf + "a charge names a city outside 1.." + std::to_string(in.n()));
        if(seen[at(city)])
            return fail(leaf + "city " + std::to_string(city + 1) + " has two charges");
        seen[at(city)] = 1;
        charge[at(city)] = value;
    }
    std::int64_t correction = 0;
    for(int x = 0; x < in.n(); ++x)
    {
        const std::int64_t ch = charge[at(x)];
        if(ch > 0 && box[at(x)].hi < 0)
            return fail(leaf + "the charge of city " + std::to_string(x + 1) + " is positive and its case has no largest number of landings");
        const std::int64_t end = ch >= 0 ? std::max<std::int64_t>(box[at(x)].hi, 0) : box[at(x)].lo;
        std::int64_t term = 0;
        if(!mulChecked(ch, end, term) || !addChecked(correction, term, correction))
            return fail(leaf + "the bound overflows 64-bit arithmetic");
    }
    // The charges of the flights of an `fleaf`, and their correction (fboxEnd).
    for(const FlightPrice& f : node.fcharges)
    {
        if(f.from < 0 || f.from >= L || f.to < 0 || f.to >= L)
            return fail(leaf + "a flight charge names a location outside 0.." + std::to_string(L - 1));
        const LandRange& range = fbox[at(f.from) * at(L) + at(f.to)];
        if(f.price > 0 && range.hi < 0)
            return fail(leaf + "the charge of the flight " + std::to_string(f.from) + " -> " + std::to_string(f.to) +
                        " is positive and its case has no largest number of flights");
        const std::int64_t end = f.price >= 0 ? std::max<std::int64_t>(range.hi, 0) : range.lo;
        std::int64_t term = 0;
        if(!mulChecked(f.price, end, term) || !addChecked(correction, term, correction))
            return fail(leaf + "the bound overflows 64-bit arithmetic");
    }
    PriceProof prices;
    prices.level = level;
    prices.q = node.q;
    prices.prices = node.prices;
    const PriceEvaluation e = evaluatePrice(in, prices, true, listed, &charge, node.flight ? &node.fcharges : nullptr);
    if(!e.verified)
        return fail(leaf + e.error);
    Cost bound = kInfCost;
    if(e.reachable)
    {
        std::int64_t value = 0;
        if(correction == std::numeric_limits<std::int64_t>::min() || !addChecked(e.value, -correction, value))
            return fail(leaf + "the bound overflows 64-bit arithmetic");
        bound = std::min<Cost>(kInfCost, std::max<std::int64_t>(0, ceilDiv(value, node.q)));
    }
    out.bound = std::min(out.bound, bound);
}
} // namespace

SplitEvaluation evaluateSplit(const Instance& in, const SplitProof& proof, const std::vector<CentralEntry>& listed)
{
    SplitEvaluation out;
    out.bound = kInfCost;
    std::vector<LandRange> box(static_cast<std::size_t>(in.n()));
    std::vector<LandRange> fbox(static_cast<std::size_t>(in.n() + 2) * static_cast<std::size_t>(in.n() + 2));
    evaluateSplitNode(in, proof.level, proof.tree, box, fbox, listed, 0, out);
    out.verified = out.error.empty();
    if(!out.verified)
        out.bound = 0;
    return out;
}

PriceSearch searchPrices(const Instance& in, Time level, std::optional<Cost> target, const PriceSearchOptions& options)
{
    PriceSearch out;
    const bool costs = target.has_value();
    const int n = in.n(), L = n + 2, goal = n + 1;
    const auto at = [](std::int64_t v) { return static_cast<std::size_t>(v); };
    if(level < 0)
    {
        out.skipped = true;
        return out;
    }
    const std::vector<PriceFlight> all = triLowerFlights(in);
    // The size caps: the checkers' evaluation on the unscaled times, and the
    // dynamic programs of the ascent on the times divided by the gcd of the durations.
    const std::uint64_t F = all.size();
    if((static_cast<std::uint64_t>(level) + 1) * F > options.verifyWork)
    {
        out.skipped = true;
        return out;
    }
    // The linear program first: its proof, or its verdict that no prices reach the target.
    if(options.program)
    {
        PriceProgram program = solvePriceProgram(in, level, target, options);
        out.program = program.ran;
        out.pivots = program.pivots;
        out.evaluations = program.evaluations;
        out.programFinished = program.finished;
        if(program.proof)
        {
            out.proof = std::move(program.proof);
            out.byProgram = true;
        }
        if(out.proof || program.finished)
            return out;
    }
    Time g = 0;
    for(std::size_t i = 0; i < in.d.size(); ++i)
        g = std::gcd(std::gcd(g, in.d[i]), in.dbar[i]);
    if(g == 0)
        g = 1;
    const Time Ms = level / g;
    const std::uint64_t perEvaluation = (static_cast<std::uint64_t>(Ms) + 1) * F;
    const std::uint64_t affordable = options.work / std::max<std::uint64_t>(perEvaluation, 1);
    const int iterations = static_cast<int>(std::min<std::uint64_t>(static_cast<std::uint64_t>(std::max(options.iterations, 0)), affordable));
    if(iterations < options.minIterations)
    {
        out.skipped = !out.program;
        return out;
    }

    // The arcs of the ascent: every flight but the self-loops, whose price stays 0
    // (a route never needs one, and a walk only pays its landing cost there).
    struct Arc
    {
        int from, to;
        Time duration; // in units of g
        double land;   // landing cost at `to`, 0 without a target
        double cap;    // largest price: q c(to) for a flight of duration 0 (0 without a target)
    };
    std::vector<Arc> arcs;
    for(const PriceFlight& f : all)
        if(f.from != f.to)
        {
            const double land = costs ? static_cast<double>(landing(in, f.to)) : 0.0;
            arcs.push_back({f.from, f.to, f.duration / g, land, f.duration == 0 ? land : std::numeric_limits<double>::infinity()});
        }
    const std::size_t A = arcs.size();
    constexpr double kInf = std::numeric_limits<double>::infinity();
    constexpr double kEps = 1e-12;
    std::vector<double> mu(A, 0.0), bestMu(A, 0.0), w(A), grad(A);
    std::vector<double> V((at(Ms) + 1) * at(L));
    std::vector<int> predArc((at(Ms) + 1) * at(L));
    std::vector<Time> predTime((at(Ms) + 1) * at(L));
    std::vector<double> rho(at(L));
    std::vector<int> rhoPred(at(L));
    std::vector<int> count(A);
    double best = -kInf;

    // The verified bound of the prices mu scaled by each denominator, rounded,
    // within the evaluation budget.
    const std::uint64_t perVerification = (static_cast<std::uint64_t>(level) + 1) * F;
    std::uint64_t verificationWork = 0;
    const auto tryIntegers = [&](const std::vector<double>& real) -> bool {
        for(std::int64_t q : options.denominators)
        {
            if(verificationWork + perVerification > options.evaluationWork)
                return false;
            verificationWork += perVerification;
            PriceProof proof;
            proof.level = level;
            proof.q = q;
            for(std::size_t k = 0; k < A; ++k)
            {
                double scaled = std::round(static_cast<double>(q) * real[k]);
                if(arcs[k].duration == 0)
                    scaled = std::min(scaled, costs ? static_cast<double>(q) * arcs[k].land : 0.0);
                if(scaled >= 1 && scaled < 1e15)
                    proof.prices.push_back({arcs[k].from, arcs[k].to, static_cast<std::int64_t>(scaled)});
            }
            const PriceEvaluation e = evaluatePrice(in, proof, costs);
            ++out.evaluations;
            if(e.verified && (costs ? e.bound >= *target : e.infeasible))
            {
                out.proof = std::move(proof);
                return true;
            }
        }
        return false;
    };

    for(int it = 0; it < iterations; ++it)
    {
        ++out.iterations;
        for(std::size_t k = 0; k < A; ++k)
            w[k] = arcs[k].land - mu[k];
        // The least weight of a walk from (C_I, 0) to (C_G, Ms), and an argmin walk.
        const auto idx = [&](Time tau, int x) { return at(tau) * at(L) + at(x); };
        for(Time tau = 0; tau <= Ms; ++tau)
        {
            for(int x = 0; x < L; ++x)
            {
                const std::size_t i = idx(tau, x);
                if(tau == 0)
                {
                    V[i] = x == 0 ? 0.0 : kInf;
                    predArc[i] = -2;
                }
                else
                {
                    V[i] = V[idx(tau - 1, x)];
                    predArc[i] = -1; // waiting
                    predTime[i] = tau - 1;
                }
            }
            for(std::size_t k = 0; k < A; ++k)
                if(arcs[k].duration > 0 && arcs[k].duration <= tau)
                {
                    const double candidate = V[idx(tau - arcs[k].duration, arcs[k].from)] + w[k];
                    const std::size_t i = idx(tau, arcs[k].to);
                    if(candidate < V[i] - kEps)
                    {
                        V[i] = candidate;
                        predArc[i] = static_cast<int>(k);
                        predTime[i] = tau - arcs[k].duration;
                    }
                }
            for(int round = 0; round < L; ++round)
            {
                bool changed = false;
                for(std::size_t k = 0; k < A; ++k)
                    if(arcs[k].duration == 0)
                    {
                        const double candidate = V[idx(tau, arcs[k].from)] + w[k];
                        const std::size_t i = idx(tau, arcs[k].to);
                        if(candidate < V[i] - kEps)
                        {
                            V[i] = candidate;
                            predArc[i] = static_cast<int>(k);
                            predTime[i] = tau;
                            changed = true;
                        }
                    }
                if(!changed)
                    break;
            }
        }
        if(V[idx(Ms, goal)] == kInf)
        {
            // No walk reaches C_G by the level: no plan does (any prices prove it).
            tryIntegers(std::vector<double>(A, 0.0));
            return out;
        }
        std::ranges::fill(count, 0);
        for(Time tau = Ms, x = goal; predArc[idx(tau, static_cast<int>(x))] != -2;)
        {
            const std::size_t i = idx(tau, static_cast<int>(x));
            const int k = predArc[i];
            if(k >= 0)
            {
                ++count[at(k)];
                x = arcs[at(k)].from;
            }
            tau = predTime[i];
        }
        // The least price of a route from C_I to C_G (prices are >= 0).
        std::ranges::fill(rho, kInf);
        std::ranges::fill(rhoPred, -1);
        rho[0] = 0.0;
        for(int round = 0; round < L; ++round)
        {
            bool changed = false;
            for(std::size_t k = 0; k < A; ++k)
                if(rho[at(arcs[k].from)] + mu[k] < rho[at(arcs[k].to)] - kEps)
                {
                    rho[at(arcs[k].to)] = rho[at(arcs[k].from)] + mu[k];
                    rhoPred[at(arcs[k].to)] = static_cast<int>(k);
                    changed = true;
                }
            if(!changed)
                break;
        }
        const double value = in.p * V[idx(Ms, goal)] + in.t * rho[at(goal)];
        if(value > best + 1e-9)
        {
            best = value;
            bestMu = mu;
            const bool reached = costs ? best > static_cast<double>(*target) - 1 + 1e-9 : best > 1e-9;
            if(reached && tryIntegers(bestMu))
                return out;
        }
        // A supergradient: t per arc of the route, -p per use of an arc by the walk.
        double norm2 = 0;
        for(std::size_t k = 0; k < A; ++k)
            grad[k] = -static_cast<double>(in.p) * count[k];
        for(int x = goal; rhoPred[at(x)] >= 0; x = arcs[at(rhoPred[at(x)])].from)
            grad[at(rhoPred[at(x)])] += in.t;
        for(double v : grad)
            norm2 += v * v;
        if(norm2 == 0)
            break; // mu maximises the dual: the target is out of reach
        // Polyak's step towards the goal, projected on 0 <= mu <= cap.
        const double aim = costs ? static_cast<double>(*target) + 0.5 : 1.0;
        const double step = std::max(aim - value, 1e-3) / norm2;
        for(std::size_t k = 0; k < A; ++k)
            mu[k] = std::clamp(mu[k] + step * grad[k], 0.0, arcs[k].cap);
    }
    return out;
}
} // namespace zeno
