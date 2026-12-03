#pragma once

#include <zeno/instance.hpp>
#include <zeno/plan.hpp>

#include <cstdint>
#include <vector>

namespace zeno
{
/// Run configurations: plans for p planes and t = p + 1 passengers that may
/// fly between central cities (doc/theory/guarantees.md, Definition 7.5).
///
/// With one passenger more than planes, exactly one flight is flown back
/// empty towards C_I, in pieces. A run configuration names
///  - a return route C_G -> y_1 -> ... -> y_k -> C_I through distinct cities,
///    whose k + 1 flights are flown empty;
///  - a partition of these flights into at most p ordered lists, the blocks:
///    the flights of the route that one plane flies, in its order;
///  - a city for each crossing C_I -> z -> C_G that a block needs (before the
///    flight out of C_G, after the flight into C_I), and a city x for the
///    planes without block, which fly C_I -> x -> C_G.
/// The plane of a block flies from C_I to the origin of its first flight,
/// then that flight, then to the origin of the next one, and so on, and
/// after its last flight to C_G, by direct flights. A timetable gives every
/// flight of the route a departure such that the legs of every block follow
/// one another from time 0 and flight i + 1 leaves no later than flight i
/// arrives: the passenger that the plane of flight i + 1 leaves in y_i waits
/// there for the plane of flight i. The least makespan of a timetable is a
/// longest path in a graph on the flights.
///
/// What the solver uses of this: nothing but the plans. Every plan returned
/// was built with explicit legs and passengers and accepted by checkPlan
/// (CentralLegs::Allow) with exactly its point, so every point is achieved,
/// for any central table. That the run configurations give the whole front
/// under the triangle inequality (Theorem 7.7 of guarantees.md, proved on
/// paper only) is not used: no bound, and no "exact" verdict, comes from
/// this file.
struct RunConfigOptions
{
    /// Work limit: timetables solved (one longest-path computation on at most
    /// n + 3 nodes each) plus route extensions tried. The routes are
    /// enumerated by increasing number of cities, so a limit that is reached
    /// cuts the longest routes. The enumeration is deterministic: it does not
    /// read the clock.
    std::uint64_t work = 2'000'000;
};

struct RunPoint
{
    FrontPoint point;
    Plan plan;            ///< realises `point`; checked by checkPlan
    bool central = false; ///< the plan flies between two central cities
};

struct RunConfigResult
{
    /// The Pareto set of the run configurations enumerated, without the
    /// points that a point of `known` weakly dominates. By increasing makespan.
    std::vector<RunPoint> points;
    std::uint64_t evaluated = 0; ///< timetables solved
    bool complete = true;        ///< every route was enumerated (or pruned) within the work limit
    /// The routes through at most this many cities were all enumerated (or
    /// pruned): n when `complete`.
    int routeCities = 0;
    /// Plans that checkPlan did not accept with their predicted point, and so
    /// were dropped. Expected to be 0; counted, not hidden.
    std::uint64_t rejected = 0;
};

/// Whether solveBracket adds run configurations for this instance (switch
/// run-configs): non-symmetric durations, t = p + 1 with at least two planes,
/// and a central table that violates (A1-NS). Under (A1-NS) no plan with a
/// central flight improves the front (Corollary 5.6), and with one plane the
/// front is known under (H) (Corollary 5.18).
[[nodiscard]] bool runConfigurationsApply(const Instance& instance);

/// The run configurations of a valid instance with t = p + 1 (any p >= 1, any
/// central table), against the points `known` (a Pareto front by increasing
/// makespan, possibly empty): a configuration is kept only if no point of
/// `known`, and no other configuration, weakly dominates it. A route prefix
/// is pruned when every configuration on it is weakly dominated: its makespan
/// is at least dist(C_I, a) + dur(a, b) + dist(b, C_G) for each of its
/// flights a -> b (shortest routes in the instance's flights), and its cost
/// at least the landings of the route plus one landing per plane.
/// Throws std::invalid_argument unless t = p + 1.
[[nodiscard]] RunConfigResult runConfigurations(const Instance& instance, const Front& known, const RunConfigOptions& options = {});
} // namespace zeno
