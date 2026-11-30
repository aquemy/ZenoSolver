#pragma once

#include <zeno/instance.hpp>
#include <zeno/one_plane.hpp>
#include <zeno/plan.hpp>

#include <cstdint>
#include <vector>

namespace zeno
{
/// The front of the plans without hand-over: plans in which no passenger is
/// carried by two different planes (Definition 5.14 of
/// doc/theory/exact-front.md).
///
/// With the crossing weight w_x = d_x + dbar_x, E_odd(T) is the least cost of
/// a partition of 2t - p landings into p groups of odd sizes with every
/// w(X_k) <= T; the front is the set of points (E_odd(T), T) where E_odd drops
/// (Proposition 6.10). The levels are makespans, not half makespans. The front
/// is exact for every central table that satisfies the hub triangles through
/// C_I, (H): d_c(i, j) >= |d_i - d_j|, or (A1-NS), whatever dbar
/// (Theorem 5.17); with one plane it is the whole front under (H)
/// (Corollary 5.18). The Lean function solveFrontNH computes the same front
/// and is proved correct (Theorem 6.11); this code is not verified.
struct NoHandoverResult
{
    Front front; ///< by increasing makespan
    /// With `plans`: for every point, its odd partition (city indices per plane)
    /// and the plan that flies it, checked by checkPlan: every plane flies its
    /// group as crossings C_I -> x -> C_G carrying a new passenger and
    /// C_G -> x -> C_I empty (Theorem 5.17(a)).
    std::vector<std::vector<std::vector<int>>> groups;
    std::vector<Plan> plans;
    Time highestLevel = 0;          ///< (2t - p) * max_x w_x
    std::uint64_t evaluations = 0;  ///< levels at which E_odd was computed
};

/// E_odd(level) from a one-plane table for the weights w (Lemma 6.1): the DP
/// over planes with odd group sizes, Odd_{j+1}(u) = min over odd r <= u of
/// G[r][level] + Odd_j(u - r). `landings` = 2t - p must not exceed the
/// table's maxLandings, nor `level` its maxLevel.
[[nodiscard]] Cost oddPartitionCost(const OnePlaneTable& table, int planes, int landings, Time level);

/// The odd partition behind a finite E_odd(level): the group sizes from the
/// DP, each group a cheapest multiset of the table (OnePlaneTable::witness).
[[nodiscard]] std::vector<std::vector<int>> oddPartition(const OnePlaneTable& table, int planes, int landings, Time level);

/// The plan of Theorem 5.17(a) for an odd partition (groups of city indices).
[[nodiscard]] Plan crossingPlan(const Instance& instance, const std::vector<std::vector<int>>& groups);

/// Whether some passenger is carried by legs of two different planes.
[[nodiscard]] bool hasHandover(const Plan& plan);

/// Whether the central table satisfies (H): d_c(i, j) >= |d_i - d_j| for all
/// central i != j (the default table does, as it satisfies (A1)).
[[nodiscard]] bool hubTrianglesCI(const Instance& instance);

/// The front of the plans without hand-over (see NoHandoverResult). Throws
/// std::invalid_argument for invalid instances (Instance::validate).
[[nodiscard]] NoHandoverResult solveNoHandover(const Instance& instance, unsigned threads = 0, bool plans = false);
} // namespace zeno
