// Unit tests of the front without hand-over (Theorems 5.17 and 6.11 of
// doc/theory/exact-front.md, zeno::solveNoHandover): against an independent
// enumeration of the odd partitions, its plans checked by simulation and free of
// hand-overs, and its relation to the full symmetric front (zeno::solveFront).
#include <zeno/no_handover.hpp>
#include <zeno/solve.hpp>

#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <map>
#include <random>
#include <string>
#include <utility>
#include <vector>

namespace
{
int failures = 0;

void check(bool ok, const std::string& what)
{
    if(!ok && ++failures <= 20)
        std::cerr << "FAIL: " << what << "\n";
}

using Points = std::vector<std::pair<zeno::Cost, zeno::Time>>;

// The minimal points of a set of (cost, makespan) pairs, by increasing cost.
Points minimal(Points pts)
{
    std::ranges::sort(pts);
    Points out;
    for(const auto& p : pts)
        if(out.empty() || p.second < out.back().second)
            out.push_back(p);
    return out;
}

// The front of the odd partitions by enumeration: the (cost, weight) Pareto
// sets of the r-multisets, then of the p groups of odd sizes summing to 2t - p,
// with the largest weight. Shares no code with the library.
Points oddFront(const zeno::Instance& in)
{
    const int n = in.n();
    const int s = 2 * in.t - in.p;
    std::vector<Points> groups{{{0, 0}}};
    for(int r = 1; r <= s; ++r)
    {
        Points next;
        for(const auto& [c, w] : groups.back())
            for(int x = 0; x < n; ++x)
                next.emplace_back(c + in.c[static_cast<std::size_t>(x)],
                                  w + in.d[static_cast<std::size_t>(x)] + in.dbar[static_cast<std::size_t>(x)]);
        groups.push_back(minimal(next));
    }
    std::map<int, Points> planes{{0, {{0, 0}}}};
    for(int k = 0; k < in.p; ++k)
    {
        std::map<int, Points> next;
        for(const auto& [u, pts] : planes)
            for(int r = 1; u + r <= s; r += 2)
                for(const auto& [c, w] : pts)
                    for(const auto& [c2, w2] : groups[static_cast<std::size_t>(r)])
                        next[u + r].emplace_back(c + c2, std::max(w, w2));
        planes.clear();
        for(auto& [u, pts] : next)
            planes[u] = minimal(pts);
    }
    return planes.contains(s) ? planes[s] : Points{};
}

Points asPoints(const zeno::Front& front)
{
    Points out;
    for(const auto& p : front)
        out.emplace_back(p.cost, p.makespan);
    std::ranges::sort(out);
    return out;
}

zeno::Instance randomInstance(std::mt19937& rng, bool symmetric)
{
    auto uni = [&](int lo, int hi) { return std::uniform_int_distribution<int>(lo, hi)(rng); };
    zeno::Instance in;
    const int n = uni(1, 4);
    in.t = uni(1, 6);
    in.p = uni(1, in.t);
    const int lo = uni(0, 4) == 0 ? 0 : 1;
    for(int i = 0; i < n; ++i)
    {
        in.d.push_back(uni(lo, 9));
        in.dbar.push_back(symmetric ? in.d.back() : uni(lo, 9));
        in.c.push_back(uni(0, 20));
    }
    return in;
}
} // namespace

int main()
{
    // A small symmetric instance: the front needs a hand-over.
    {
        zeno::Instance in;
        in.d = {1, 2};
        in.dbar = {1, 2};
        in.c = {5, 1};
        in.t = 3;
        in.p = 2;
        const auto nh = asPoints(zeno::solveNoHandover(in).front);
        check(nh == Points{{4, 12}, {8, 10}, {12, 8}, {16, 6}}, "example: the front without hand-over");
        const auto full = asPoints(zeno::solveFront(in).front);
        check(full == Points{{4, 8}, {12, 6}, {20, 4}}, "example: the full front");
    }

    std::mt19937 rng(20261130);
    int compared = 0;
    int differ = 0;
    for(int trial = 0; trial < 400; ++trial)
    {
        const bool symmetric = trial % 2 == 0;
        const zeno::Instance in = randomInstance(rng, symmetric);
        const std::string name = "trial " + std::to_string(trial);
        const zeno::NoHandoverResult result = zeno::solveNoHandover(in, 1, true);
        const Points got = asPoints(result.front);
        check(got == oddFront(in), name + ": the front of the odd partitions");
        ++compared;
        // The front is by increasing makespan and decreasing cost.
        for(std::size_t i = 1; i < result.front.size(); ++i)
            check(result.front[i - 1].makespan < result.front[i].makespan && result.front[i - 1].cost > result.front[i].cost,
                  name + ": the front is ordered");
        // Every point is flown by a checked plan without hand-over, of the same cost and makespan.
        check(result.plans.size() == result.front.size(), name + ": one plan per point");
        for(std::size_t i = 0; i < result.plans.size(); ++i)
        {
            const zeno::PlanCheck pc = zeno::checkPlan(in, result.plans[i]);
            check(pc.ok && pc.cost == result.front[i].cost && pc.makespan == result.front[i].makespan, name + ": plan " + std::to_string(i));
            check(!zeno::hasHandover(result.plans[i]), name + ": no hand-over in plan " + std::to_string(i));
            for(const auto& group : result.groups[i])
                check(group.size() % 2 == 1, name + ": odd groups");
        }
        if(!symmetric)
            continue;
        // Symmetric: every plan without hand-over is a plan, so the full front weakly
        // dominates every point; with one plane, or as many planes as passengers, the
        // two fronts are equal (Corollary 5.18; Theorem 4.5 with groups of one landing).
        const Points full = asPoints(zeno::solveFront(in).front);
        for(const auto& [c, m] : got)
            check(std::ranges::any_of(full, [&](const auto& f) { return f.first <= c && f.second <= m; }), name + ": dominated by the full front");
        if(in.p == 1 || in.p == in.t)
            check(got == full, name + ": one plane or p = t, same front");
        if(got != full)
            ++differ;
    }
    // A plan with a hand-over is detected.
    {
        zeno::Plan plan;
        plan.planes = {{{0, 1, 0, 1, 0}}, {{1, 3, 1, 2, 0}}};
        check(zeno::hasHandover(plan), "hasHandover detects a passenger on two planes");
    }
    std::cout << compared << " fronts compared with the enumeration; " << differ << " of the symmetric ones need a hand-over\n";
    if(failures > 0)
    {
        std::cerr << failures << " failure(s)\n";
        return EXIT_FAILURE;
    }
    std::cout << "all no-hand-over tests passed\n";
    return EXIT_SUCCESS;
}
