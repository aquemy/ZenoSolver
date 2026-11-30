// Unit tests of the work bound (Proposition 3.7 of doc/theory/exact-front.md):
// W = ceil((2t - p) Phi / p) with Phi the shortest route from C_I to C_G
// (zeno::workBound).
#include <zeno/flights.hpp>

#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <random>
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

std::size_t at(int v) { return static_cast<std::size_t>(v); }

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

/// The shortest route from C_I to C_G by Floyd-Warshall over C_I (0), the
/// cities (1..n) and C_G (n + 1), with no flight between the hubs.
zeno::Time shortestRoute(const zeno::Instance& in)
{
    const int n = in.n(), goal = n + 1;
    constexpr zeno::Time inf = std::numeric_limits<zeno::Time>::max() / 4;
    std::vector<std::vector<zeno::Time>> dist(at(n + 2), std::vector<zeno::Time>(at(n + 2), inf));
    for(int a = 0; a <= goal; ++a)
        dist[at(a)][at(a)] = 0;
    for(int i = 1; i <= n; ++i)
    {
        dist[0][at(i)] = dist[at(i)][0] = in.d[at(i - 1)];
        dist[at(goal)][at(i)] = dist[at(i)][at(goal)] = in.dbar[at(i - 1)];
        for(int j = 1; j <= n; ++j)
            if(i != j)
                dist[at(i)][at(j)] = in.centralFlight(i - 1, j - 1);
    }
    for(int k = 0; k <= goal; ++k)
        for(int a = 0; a <= goal; ++a)
            for(int b = 0; b <= goal; ++b)
                dist[at(a)][at(b)] = std::min(dist[at(a)][at(b)], dist[at(a)][at(k)] + dist[at(k)][at(b)]);
    return dist[0][at(goal)];
}

// W = ceil((2t - p) Phi / p).
void testWorkBoundOf()
{
    check(zeno::workBoundOf(4, 3, 2) == 8, "Example 5.10: ceil(4 * 4 / 2) = 8");
    check(zeno::workBoundOf(3, 3, 2) == 6, "ceil(4 * 3 / 2) = 6");
    check(zeno::workBoundOf(5, 4, 3) == 9, "ceil(5 * 5 / 3) = 9, rounded up");
    check(zeno::workBoundOf(7, 2, 2) == 7, "p = t: W = Phi");
    check(zeno::workBoundOf(5, 3, 1) == 25, "one plane: (2t - 1) Phi");
    check(zeno::workBoundOf(0, 4, 3) == 0, "Phi = 0: W = 0");
}

// workBound on fixed instances: Phi, the one-city Phi, W and the potential.
void testFixedInstances()
{
    // Example 5.10: d = (1, 3), dbar = (3, 1), a central flight of 2. The
    // shortest route crosses one city (4), so both forms of W are 8.
    zeno::Instance shuttle = instance({1, 3}, {3, 1}, {6, 1}, 3, 2);
    shuttle.central = zeno::FlightTable{{0, 2}, {2, 0}};
    const zeno::WorkBound w = zeno::workBound(shuttle);
    check(w.phi == 4 && w.hubPhi == 4 && w.bound == 8 && w.hubBound == 8, "Example 5.10: Phi 4, W 8");
    check(w.potential == std::vector<zeno::Time>{1, 3}, "Example 5.10: the potential is the shortest route to each city");

    // A shortcut: C_I -> c1 -> c2 -> C_G lasts 1 + 1 + 1 = 3, a single city 10.
    zeno::Instance shortcut = instance({1, 9}, {9, 1}, {1, 1}, 3, 2);
    shortcut.central = zeno::FlightTable{{0, 1}, {1, 0}};
    const zeno::WorkBound s = zeno::workBound(shortcut);
    check(s.phi == 3 && s.hubPhi == 10 && s.bound == 6 && s.hubBound == 20, "shortcut: Phi 3 through central flights, 10 through one city; W 6, one-city W 20");
    check(s.potential == std::vector<zeno::Time>{1, 2}, "shortcut: the potential (1, 2)");
    check(!zeno::checkFlights(shortcut).hubTriangles, "shortcut: (T) fails");

    // The default table (no central flights given) never shortens a route.
    const zeno::Instance plain = instance({1, 9}, {9, 1}, {1, 1}, 3, 2);
    const zeno::WorkBound q = zeno::workBound(plain);
    check(q.phi == 10 && q.hubPhi == 10 && q.bound == 20, "default table: Phi = min_i (d_i + dbar_i)");
}

// On random instances and tables (some with shortcuts): Phi is the shortest
// route, the potential satisfies the five inequalities of Proposition 3.7, and
// Phi <= min_i (d_i + dbar_i) with equality under (T).
void testRandom(std::mt19937& rng, int trials)
{
    int shortcuts = 0;
    for(int trial = 0; trial < trials; ++trial)
    {
        const int n = std::uniform_int_distribution<int>(1, 5)(rng);
        const int p = std::uniform_int_distribution<int>(1, 3)(rng);
        const int t = p + std::uniform_int_distribution<int>(0, 2)(rng);
        std::uniform_int_distribution<zeno::Time> value(0, 9);
        zeno::Instance in;
        in.t = t;
        in.p = p;
        for(int i = 0; i < n; ++i)
        {
            in.d.push_back(value(rng));
            in.dbar.push_back(value(rng));
            in.c.push_back(std::uniform_int_distribution<zeno::Cost>(0, 9)(rng));
        }
        if(trial % 4 != 0)
        {
            zeno::FlightTable table(at(n), std::vector<zeno::Time>(at(n), 0));
            for(int i = 0; i < n; ++i)
                for(int j = i + 1; j < n; ++j)
                    table[at(i)][at(j)] = table[at(j)][at(i)] = value(rng) * (trial % 4);
            in.central = table;
        }
        const std::string where = "trial " + std::to_string(trial);
        const zeno::WorkBound w = zeno::workBound(in);
        check(w.phi == shortestRoute(in), where + ": Phi is the shortest route from C_I to C_G");
        zeno::Time hub = std::numeric_limits<zeno::Time>::max();
        for(int i = 0; i < n; ++i)
            hub = std::min(hub, in.d[at(i)] + in.dbar[at(i)]);
        check(w.hubPhi == hub && w.phi <= w.hubPhi, where + ": one-city Phi = min_i (d_i + dbar_i) >= Phi");
        if(zeno::checkFlights(in).hubTriangles)
            check(w.phi == w.hubPhi && w.bound == w.hubBound, where + ": under (T) the shortest route crosses one city");
        shortcuts += w.phi < w.hubPhi;
        check(w.bound == zeno::workBoundOf(w.phi, t, p) && w.hubBound == zeno::workBoundOf(w.hubPhi, t, p), where + ": W from Phi");
        for(int i = 0; i < n; ++i)
        {
            const zeno::Time v = w.potential[at(i)];
            check(0 <= v && v <= in.d[at(i)] && w.phi <= v + in.dbar[at(i)] && v <= w.phi + in.dbar[at(i)], where + ": the potential at a city");
            for(int j = 0; j < n; ++j)
                if(i != j)
                    check(v <= w.potential[at(j)] + in.centralFlight(i, j), where + ": the potential along a central flight");
        }
    }
    check(shortcuts > 0, "some random table has a shortcut");
}

} // namespace

int main(int argc, char** argv)
{
    // ut-work [trials]: the number of random instances.
    const int trials = argc > 1 ? std::atoi(argv[1]) : 300;
    std::mt19937 rng(20261130);
    testWorkBoundOf();
    testFixedInstances();
    testRandom(rng, trials);
    if(failures == 0)
        std::cout << "ut-work: all checks passed\n";
    else
        std::cerr << failures << " checks failed\n";
    return failures == 0 ? 0 : 1;
}
