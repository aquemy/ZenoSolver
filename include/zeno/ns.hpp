#pragma once

#include <zeno/flights.hpp>
#include <zeno/instance.hpp>
#include <zeno/ns_search.hpp>
#include <zeno/plan.hpp>
#include <zeno/solve.hpp>

#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace zeno
{
/// How a gap of the non-symmetric bracket is closed. Every kind but Relaxed
/// needs every plan to be weakly dominated by a role or scheduled
/// configuration. That holds under (A1-NS) (Theorem 5.3, Corollary 5.4), which
/// the comments below name, and under the hub triangles (T) for aligned
/// durations (Theorem 5.12): FlightAssumptions::schedDominated (zeno/flights.hpp)
/// tells whether one of the two holds for an instance.
enum class GapProof : std::uint8_t
{
    Open,      ///< neither lower bound reaches the cost: the true front may hold a point in the gap
    Relaxed,   ///< lemma R with role weight min(2 d, 2 dbar): no assumption on central flights
    Roles,     ///< role relaxation (each plane an odd number >= 1 of crossings, and the
               ///< loads add up to fill(X)): needs Corollary 5.4 of the theory note
               ///< (assumption A1-NS)
    Lagrangian, ///< Lagrangian relaxation of the per-city balance (lagrangianRoles): needs
                ///< Corollary 5.4 (assumption A1-NS)
    Search,    ///< exhaustive search over role configurations with exact schedules
               ///< (searchGap, Corollary 5.6): needs A1-NS (Theorem 5.3 covers every
               ///< plan, also with cities where d = dbar = 0)
    Balanced,  ///< the cheapest balanced role configuration (BalancedRoles): needs
               ///< Corollary 5.4 (assumption A1-NS)
};

/// Every lower bound the bracket computed at a gap's level T = (upper[i +
/// 1].makespan - 1) / g, for statistics (zeno --stats-json, doc/stats-json.md).
/// Costs are kInfCost when no configuration fits. Every bound but `relaxed`
/// needs the assumption that GapProof names. Lagrangian and balanced bounds are
/// cached per level, so they may have been computed for an earlier left end of
/// the gap: `target` is the cost they were computed against.
struct GapBounds
{
    Cost relaxed = 0; ///< lemma R (always computed)
    Cost roles = 0;   ///< role relaxation (always computed)
    struct Lagrangian
    {
        Cost target = 0;           ///< the subgradient search stops once it reaches this cost
        std::optional<Cost> value; ///< best bound found; nothing when the dense knapsack exceeded its cell limit
    };
    std::optional<Lagrangian> lagrangian; ///< nothing: not attempted at this level
    struct Balanced
    {
        Cost target = kInfCost; ///< pruning target of BalancedRoles
        bool complete = false;  ///< false: the program gave up (state or work limit)
        /// With `complete`: the cheapest balanced role configuration if it is
        /// below `target` (or `target` is infinite), and `target` otherwise.
        Cost value = kInfCost;
        /// The makespan of the heuristic schedule (scheduleRoles) of an optimal
        /// configuration of finite cost; nothing when none was found or tried.
        std::optional<Time> scheduledMakespan;
        /// `value` is the optimum, not just a lower bound.
        [[nodiscard]] bool exact() const noexcept { return complete && (value < target || isInf(target)); }
    };
    std::optional<Balanced> balanced; ///< nothing: not attempted at this level
    struct Search
    {
        GapSearch::Outcome outcome = GapSearch::Outcome::Incomplete;
        std::size_t configurations = 0; ///< role configurations scheduled
    };
    std::optional<Search> search; ///< nothing: not attempted for this gap (same cost and right end)
};

/// A certified bracket of the Pareto front of a (non-symmetric) instance.
///
/// `upper` lists points achieved by simulated plans: link forests whose
/// planes pick up at most once (or, by time reversal, drop off at most once),
/// so every point is a real plan and the true front weakly dominates it.
/// For the gap between upper[i] and upper[i + 1], gapLower[i] is a lower
/// bound on the cost of every plan with makespan < upper[i + 1].makespan; the
/// gap is closed when it reaches upper[i].cost. The front is exact when the
/// fastest makespan is certified and every gap is closed.
///
/// The fastest makespan has two families of bounds. `fastestLower` is the
/// largest bound of the kinds of GapProof, named by `fastestProof`; like the
/// gaps, it needs schedulable domination unless it is Relaxed. `work` is the
/// work bound of Proposition 3.7 for the central flights of the instance,
/// which needs no assumption. The fastest makespan is certified when the
/// fastest achieved point reaches one of the two (and the first holds for the
/// instance).
struct BracketResult
{
    Front upper;
    std::vector<Plan> plans;            ///< plans[i] realises upper[i] (SolveOptions::plans)
    Time fastestLower = 0;              ///< no plan has a smaller makespan
    GapProof fastestProof = GapProof::Relaxed; ///< which bound gives fastestLower
    Time fastestRelaxed = 0;            ///< lemma R's bound on the fastest makespan (no assumption)
    WorkBound work;                     ///< the work bound: no plan has a makespan below work.bound
    /// The fastest achieved point reaches the work bound, so no plan is faster.
    [[nodiscard]] bool fastestByWork() const;
    std::vector<Cost> gapLower;         ///< per gap
    std::vector<GapProof> gapProof;     ///< per gap
    std::vector<std::vector<Cost>> gapMultipliers; ///< per gap: the multipliers of a Lagrangian proof
    /// Why an open gap is open: the exact balanced program gave up (state or
    /// work limit, or out of time), or it finished below the achieved cost
    /// but no schedule found for its configuration fits in the gap (waiting,
    /// or the heuristic scheduler missed one). Empty for closed gaps.
    enum class OpenReason : std::uint8_t { None, Incomplete, Unscheduled };
    std::vector<OpenReason> openReason;
    std::vector<GapBounds> gapBounds; ///< per gap: every bound computed
    [[nodiscard]] bool exact() const;
    /// Assumptions the closed gaps rely on: "A1-NS" for every bound but lemma R.
    /// The bounds of the bracket other than the work bound do not read the
    /// central flights, so this names their assumption by its first route; when
    /// the flights violate (A1-NS) and only Theorem 5.12 applies, the
    /// certificate and the command line say "T+AL" (makeBracketCertificate,
    /// kAlignedRoute). The work bound needs none.
    [[nodiscard]] std::vector<std::string> assumptions() const;
    SolveStats stats;
};

/// Certified bracket of the front of any valid instance, symmetric or not.
/// For symmetric instances prefer solveFront, which is exact.
[[nodiscard]] BracketResult solveBracket(const Instance& instance, const SolveOptions& options = {});
} // namespace zeno
