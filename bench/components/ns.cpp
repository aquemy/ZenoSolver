// Component benchmarks of the non-symmetric bracket.
//
//   bm-ns --benchmark_filter=Bracket     solveBracket end to end
//   bm-ns --benchmark_filter=Lagrangian  the Lagrangian balance bound at one level
//   bm-ns --benchmark_filter=Balanced    the exact balanced role program at one level
//   bm-ns --benchmark_filter=Schedule    scheduling a balanced configuration
//   bm-ns --benchmark_filter=Balanced    also with the fast path (switch role-dp)
//   bm-ns --benchmark_filter=SearchGaps  the exact search of every gap of a bracket,
//                                        fast paths gap-search and schedule-search on or off
#include <zeno/legacy_input.hpp>
#include <zeno/ns.hpp>
#include <zeno/ns_search.hpp>
#include <zeno/one_plane.hpp>
#include <zeno/reduce.hpp>
#include <zeno/roles.hpp>

#include <zs_bench.hpp>

#include <random>

namespace
{
zeno::Instance randomNonSymmetric(int n, int t, int p, unsigned seed)
{
    std::mt19937 rng(seed);
    std::uniform_int_distribution<int> value(1, 30), cost(1, 50);
    zeno::Instance in;
    for(int i = 0; i < n; ++i)
    {
        in.d.push_back(value(rng));
        in.dbar.push_back(value(rng));
        in.c.push_back(cost(rng));
    }
    in.t = t;
    in.p = p;
    return in;
}

// End to end, with t - p (the number of links) swept.
void BM_Bracket(benchmark::State& state)
{
    const auto in = randomNonSymmetric(static_cast<int>(state.range(0)), static_cast<int>(state.range(1)), 3, 7);
    zeno::BracketResult result;
    for(auto _ : state)
        result = zeno::solveBracket(in);
    std::size_t open = 0;
    for(auto g : result.gapProof)
        open += g == zeno::GapProof::Open;
    state.counters["points"] = static_cast<double>(result.upper.size());
    state.counters["open_gaps"] = static_cast<double>(open);
    state.counters["exact"] = result.exact() ? 1 : 0;
    state.counters["evaluations"] = static_cast<double>(result.stats.exactCalls);
    zs::bench::reportPeakRss(state);
}
BENCHMARK(BM_Bracket)->ArgsProduct({{3, 6}, {5, 6, 7}})->Unit(benchmark::kMillisecond);

struct Level
{
    zeno::ReducedInstance r;
    zeno::OnePlaneTable fill;
    zeno::Time T;
    explicit Level(const zeno::Instance& in)
        : r(zeno::reduce(in))
        , fill(r.fill, r.c, r.maxGroup(), r.highestLevel())
        , T((r.lowestLevel() + r.highestLevel()) / 2) {}
};

void BM_Lagrangian(benchmark::State& state)
{
    const Level level(randomNonSymmetric(static_cast<int>(state.range(0)), static_cast<int>(state.range(1)), 3, 11));
    for(auto _ : state)
        benchmark::DoNotOptimize(zeno::lagrangianRoles(level.r, level.T, zeno::kInfCost, 20));
    state.counters["level"] = static_cast<double>(level.T);
}
BENCHMARK(BM_Lagrangian)->ArgsProduct({{3, 6, 12}, {6, 8}})->Unit(benchmark::kMillisecond);

// range(2): the fast path (switch role-dp) off (0) or on (1).
void BM_Balanced(benchmark::State& state)
{
    const Level level(randomNonSymmetric(static_cast<int>(state.range(0)), static_cast<int>(state.range(1)), 3, 11));
    const bool fast = state.range(2) != 0;
    bool complete = false;
    for(auto _ : state)
    {
        const zeno::BalancedRoles program(level.r, level.fill, level.T, 2'000'000, 50'000'000, zeno::kInfCost, nullptr, fast);
        complete = program.complete();
        benchmark::DoNotOptimize(program.value());
    }
    state.counters["complete"] = complete ? 1 : 0;
    state.counters["links"] = state.range(1) - 3;
}
BENCHMARK(BM_Balanced)->ArgsProduct({{3, 6}, {5, 6, 7}, {0, 1}})->Unit(benchmark::kMillisecond);

// searchGap on every gap of the bracket of a random instance (n = range(0),
// t = range(1), p = 3), as the bracket would call it as a last resort; the
// switches gap-search (range(2)) and schedule-search (range(3)) on or off.
// The bracket is computed once, with every switch off.
void searchGaps(benchmark::State& state, const zeno::Instance& in, bool fastGap, bool fastSchedule)
{
    zeno::SolveOptions off;
    zeno::applySwitches(off.switches, "all=off");
    off.refineSeconds = 10;
    const auto bracket = zeno::solveBracket(in, off);
    const auto r = zeno::reduce(in);
    zeno::Time maxLevel = r.highestLevel();
    for(const auto& point : bracket.upper)
        maxLevel = std::max(maxLevel, point.makespan / r.makespanPerLevel + 1);
    const zeno::OnePlaneTable fill(r.fill, r.c, r.maxGroup(), maxLevel);
    const zeno::RoleRelaxation roles(r, maxLevel);
    std::size_t closed = 0, found = 0, incomplete = 0, configurations = 0;
    for(auto _ : state)
    {
        closed = found = incomplete = configurations = 0;
        for(std::size_t i = 0; i + 1 < bracket.upper.size(); ++i)
        {
            const zeno::Time T = (bracket.upper[i + 1].makespan - 1) / r.makespanPerLevel;
            const auto g = zeno::searchGap(in, r, fill, roles, T, bracket.upper[i].cost, bracket.upper[i + 1].makespan, 2'000'000,
                                           zeno::Deadline::max(), fastGap, fastSchedule);
            closed += g.outcome == zeno::GapSearch::Outcome::Closed;
            found += g.outcome == zeno::GapSearch::Outcome::Found;
            incomplete += g.outcome == zeno::GapSearch::Outcome::Incomplete;
            configurations += g.configurations;
        }
    }
    state.counters["gaps"] = static_cast<double>(bracket.upper.size() - 1);
    state.counters["closed"] = static_cast<double>(closed);
    state.counters["found"] = static_cast<double>(found);
    state.counters["incomplete"] = static_cast<double>(incomplete);
    state.counters["configurations"] = static_cast<double>(configurations);
}
void BM_SearchGaps(benchmark::State& state)
{
    searchGaps(state, randomNonSymmetric(static_cast<int>(state.range(0)), static_cast<int>(state.range(1)), 3, 17), state.range(2) != 0,
               state.range(3) != 0);
}
BENCHMARK(BM_SearchGaps)->ArgsProduct({{3, 4}, {5, 6, 7}, {0, 1}, {0, 1}})->Unit(benchmark::kMillisecond)->Iterations(1);

// The harmful-waiting family of Proposition 5.7 of the theory note: cheap
// role configurations whose pick-ups must wait, so the search schedules
// configurations (exactSchedule) before it can close a gap. range(0): 2 or 3
// cities (d = 3, 19, 7; dbar = 3, 11, 5; c = 5, 1, 3), range(1) = t,
// range(2) = p, then the two switches.
void BM_SearchGapsWaiting(benchmark::State& state)
{
    const int n = static_cast<int>(state.range(0));
    zeno::Instance in;
    in.d = std::vector<zeno::Time>{3, 19, 7};
    in.dbar = std::vector<zeno::Time>{3, 11, 5};
    in.c = std::vector<zeno::Cost>{5, 1, 3};
    in.d.resize(static_cast<std::size_t>(n));
    in.dbar.resize(static_cast<std::size_t>(n));
    in.c.resize(static_cast<std::size_t>(n));
    in.t = static_cast<int>(state.range(1));
    in.p = static_cast<int>(state.range(2));
    searchGaps(state, in, state.range(3) != 0, state.range(4) != 0);
}
BENCHMARK(BM_SearchGapsWaiting)
    ->ArgsProduct({{2}, {7, 11, 15}, {4}, {0, 1}, {0, 1}})
    ->ArgsProduct({{3}, {7, 9, 11}, {4}, {0, 1}, {0, 1}})
    ->Unit(benchmark::kMillisecond)
    ->Iterations(1);

void BM_Schedule(benchmark::State& state)
{
    const auto in = randomNonSymmetric(4, static_cast<int>(state.range(0)), 3, 13);
    const Level level(in);
    const zeno::BalancedRoles program(level.r, level.fill, level.r.highestLevel());
    if(!program.optimal())
    {
        state.SkipWithError("no balanced configuration");
        return;
    }
    const auto config = program.reconstruct();
    for(auto _ : state)
        benchmark::DoNotOptimize(zeno::scheduleRoles(in, level.r, config).has_value());
}
BENCHMARK(BM_Schedule)->DenseRange(5, 8)->Unit(benchmark::kMicrosecond);
} // namespace
