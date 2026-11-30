#include <zeno/flights.hpp>

#include <algorithm>
#include <cstddef>
#include <limits>
#include <stdexcept>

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
