#pragma once

#include <zeno/forest.hpp>
#include <zeno/instance.hpp>
#include <zeno/plan.hpp>
#include <zeno/switches.hpp>

#include <cstdint>
#include <vector>

namespace zeno
{
/// How the levels T are visited.
enum class LevelStrategy : std::uint8_t
{
    Automatic, ///< sweep up to 2^12 levels, search beyond
    Sweep,     ///< bracket every level, then the exact DP on the open ones
    Search,    ///< bisect for the breakpoints of E
};

struct SolveOptions
{
    unsigned threads = 0; ///< 0: hardware concurrency
    bool plans = false;   ///< also build and check a plan for every front point
    LevelStrategy levels = LevelStrategy::Automatic;
    OnePlaneTable::Layout table = OnePlaneTable::Layout::Automatic;
    /// Non-symmetric bracket: limits of the balanced role program per level
    /// (states, transitions), and the time after which the refinement of open
    /// gaps stops (they stay open, with their lower bounds).
    std::size_t roleStates = 2'000'000;
    std::size_t roleWork = 50'000'000;
    double refineSeconds = 30;
    std::size_t searchWork = 20'000'000; ///< work limit of the exact gap search per gap
    /// Work limit of the enumeration of the run configurations (t = p + 1;
    /// RunConfigOptions::work in zeno/run_configs.hpp): timetables solved plus
    /// route extensions tried. It does not read the clock.
    std::uint64_t runWork = 2'000'000;
    /// Work limits of the search of the thread configurations (t >= p + 2;
    /// ThreadConfigOptions::work and setWork in zeno/thread_configs.hpp): route
    /// extensions and sets of routes tried plus timetables solved, in all and
    /// for the blocks of one set of routes. They do not read the clock.
    std::uint64_t threadWork = 3'000'000;
    std::uint64_t threadSetWork = 100'000;
    /// Work limit of the linear programs of the prices of one instance (switch
    /// price-program), in the units of PriceProgram::work (zeno/flights.hpp;
    /// measured at about 0.5 ns each on an Apple M-series, -O3, so about 1 s
    /// per instance at most). The programs run one after the other
    /// (PricePrograms), and each may use half of what remains; a program that
    /// stops at its share leaves its gap to the supergradient ascent, and its
    /// basis to the next program. It does not read the clock.
    std::uint64_t priceProgramWork = 2'000'000'000;
    /// The algorithmic optimisations, all on by default (zeno/switches.hpp).
    Switches switches;
};

/// How the value E(T) of a level was established.
enum class LevelSource : std::uint8_t
{
    Unknown,
    Closed,       ///< closed form (cheapest point)
    Bracket,      ///< lower bound L meets the pairs bound U
    Pairs,        ///< U is exact: useful trees have at most 2 planes
    Chains,       ///< L meets U3, or U3 is exact (useful trees have at most 3 planes)
    Exact,        ///< link-forest DP with trees up to maxTree planes
    Monotone,     ///< E non-increasing: equal values at both ends of an interval
};

struct SolveStats
{
    Time lowestLevel = 0, highestLevel = 0; ///< scaled half makespans
    Time scale = 1;                         ///< durations were divided by this
    int reducedCities = 0;
    int maxTree = 0;
    std::uint64_t levels = 0;              ///< levels in [lowest, highest]
    std::uint64_t closedByBracket = 0;     ///< L = U
    std::uint64_t closedByPairs = 0;       ///< U exact (maxTree <= 2)
    std::uint64_t closedByChains = 0;      ///< settled by U3
    std::uint64_t exactCalls = 0;          ///< link-forest DP evaluations
    std::uint64_t closedByMonotonicity = 0;
    LevelStats work;                       ///< summed DP work
    double secondsTable = 0, secondsBracket = 0, secondsChains = 0, secondsExact = 0, secondsPlans = 0;
};

struct SolveResult
{
    Front front;
    /// With SolveOptions::plans: plans[i] realises front[i]; each was checked
    /// by checkPlan.
    std::vector<Plan> plans;
    SolveStats stats;
};

/// Pareto front of a symmetric instance. It is exact when the central flights
/// satisfy (A1) (Theorem 4.5), as the default table does, or the triangle
/// inequality (AΔ) (Theorems 4.4 and 4.5), as metric tables do
/// (checkFlights, zeno/flights.hpp); otherwise its points are achieved, and the
/// gaps that L does not certify may hide cheaper plans (Example 4.7). Throws
/// std::invalid_argument for invalid or non-symmetric instances; the latter go
/// to solveBracket (zeno/ns.hpp).
[[nodiscard]] SolveResult solveFront(const Instance& instance, const SolveOptions& options = {});
} // namespace zeno
