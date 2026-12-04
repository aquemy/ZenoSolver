#pragma once

#include <zeno/instance.hpp>
#include <zeno/plan.hpp>

#include <cstdint>
#include <vector>

namespace zeno
{
/// Thread configurations: plans for p planes and t = p + r passengers, r >= 1,
/// that may fly between central cities (doc/theory/exact-front.md, Definition
/// 5.23). The run configurations (zeno/run_configs.hpp) are the case r = 1.
///
/// A thread configuration names
///  - r return routes C_G -> y_1 -> ... -> y_k -> C_I, each through distinct
///    cities, whose flights are flown empty (two routes may share cities, and
///    a route may occur several times);
///  - a partition of the flights of all the routes into at most p ordered
///    lists, the blocks: the flights one plane flies, in its order;
///  - a city for every way of a plane from C_I to C_G (a connection): before
///    a flight out of C_G when the plane is in C_I, after its last flight when
///    that one ends in C_I, and for the planes without block, which fly
///    C_I -> x -> C_G.
/// The plane of a block goes from C_I to the origin of its first flight,
/// flies it, goes to the origin of the next one, and so on, and to C_G after
/// its last flight; each way is no leg, one direct flight, or a connection.
/// A timetable gives every flight a departure such that the legs of every
/// block follow one another from time 0 and, on every route, flight i + 1
/// leaves no later than flight i arrives: the passenger that the plane of
/// flight i + 1 leaves in y_i waits there for the plane of flight i. The
/// least latest arrival over the timetables is a longest path in a graph on
/// the flights.
///
/// What the solver uses of this: nothing but the plans. Every plan returned
/// was built with explicit legs and passengers and accepted by checkPlan
/// (CentralLegs::Allow) with exactly its point, so every point is achieved,
/// for any central table. That the thread configurations give the whole
/// front under the triangle inequality (Theorem 5.24 and Corollary 5.25,
/// machine-checked) is not used: no bound, and no "exact" verdict, comes from
/// this file, and a search that ends without a point proves nothing.

/// A region where a better plan is looked for: the plans of makespan at most
/// `makespan` and cost at most `cost`. `costFloor` is a lower bound, known to
/// the caller, on the cost of every plan of the region: once a point of that
/// cost is found, nothing cheaper is looked for there. It directs the search
/// and nothing else: a wrong floor loses points, it never adds one.
struct ThreadTarget
{
    Time makespan = 0;
    Cost cost = kInfCost;
    Cost costFloor = 0;
};

struct ThreadConfigOptions
{
    /// Work limit: route extensions and sets of routes tried, plus timetables
    /// solved (the relaxed ones of the search and the exact ones; a longest
    /// path on at most (n + 1) r + 2 nodes each). The sets of routes are tried
    /// by increasing total number of cities, so a limit that is reached cuts
    /// the longest routes. The search is deterministic: it reads no clock.
    std::uint64_t work = 3'000'000;
    /// The share of `work` that the blocks of one set of routes may use: a
    /// set that needs more is left unfinished and the search goes on with the
    /// next one. 0: the whole limit.
    std::uint64_t setWork = 100'000;
    /// A lower bound, known to the caller, on the makespan of every plan:
    /// nothing faster is looked for. Like ThreadTarget::costFloor it directs
    /// the search and nothing else.
    Time makespanFloor = 0;
};

struct ThreadPoint
{
    FrontPoint point;
    Plan plan;            ///< realises `point`; checked by checkPlan
    bool central = false; ///< the plan flies between two central cities
};

struct ThreadConfigResult
{
    /// The Pareto set of the thread configurations found inside the targets.
    /// By increasing makespan.
    std::vector<ThreadPoint> points;
    std::uint64_t routeSets = 0;  ///< sets of r routes whose blocks were searched
    std::uint64_t timetables = 0; ///< timetables solved, relaxed and exact
    std::uint64_t work = 0;       ///< units of ThreadConfigOptions::work used
    /// Every set of routes was searched to its end (or pruned) within the
    /// limits: with the whole plane as only target and no floor, `points` is
    /// then the Pareto set of all the thread configurations.
    bool complete = true;
    /// The sets of routes through at most this many cities in total were all
    /// searched to their end (or pruned); n r when `complete`.
    int routeCities = 0;
    std::uint64_t setsCut = 0; ///< sets of routes left unfinished at ThreadConfigOptions::setWork
    bool workCut = false;      ///< the search stopped at ThreadConfigOptions::work
    /// Plans that checkPlan did not accept with their predicted point, and so
    /// were dropped. Expected to be 0; counted, not hidden.
    std::uint64_t rejected = 0;
};

/// Whether solveBracket searches thread configurations for this instance
/// (switch thread-configs): non-symmetric durations, t >= p + 2, and a central
/// table that violates (A1-NS). Under (A1-NS) no plan with a central flight
/// improves the front (Corollary 5.6); t = p + 1 is the run configurations'.
[[nodiscard]] bool threadConfigurationsApply(const Instance& instance);

/// Searches the thread configurations of a valid instance with t > p (any
/// central table) for points inside `targets`. A point found splits the
/// targets that contain it, so the points returned are the Pareto set of what
/// was found, and no point of it weakly dominates another. The search places
/// the flights of a set of routes one by one into the blocks and prunes a
/// partial placement when no completion can be inside a target: its makespan
/// is at least that of the timetable of the blocks built so far with every
/// way a shortest route of the instance's flights, and its cost at least the
/// landings of the routes, those ways that no later flight can remove, and
/// one landing per plane.
/// Throws std::invalid_argument unless t > p.
[[nodiscard]] ThreadConfigResult threadConfigurations(const Instance& instance, const std::vector<ThreadTarget>& targets,
                                                      const ThreadConfigOptions& options = {});
} // namespace zeno
