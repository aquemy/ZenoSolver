#pragma once

#include <zeno/instance.hpp>
#include <zeno/plan.hpp>
#include <zeno/solve.hpp>

#include <cstdint>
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

/// A certified bracket of the Pareto front of a (non-symmetric) instance.
///
/// `upper` lists points achieved by simulated plans: link forests whose
/// planes pick up at most once (or, by time reversal, drop off at most once),
/// so every point is a real plan and the true front weakly dominates it.
/// For the gap between upper[i] and upper[i + 1], gapLower[i] is a lower
/// bound on the cost of every plan with makespan < upper[i + 1].makespan; the
/// gap is closed when it reaches upper[i].cost. The front is exact when the
/// fastest makespan is certified and every gap is closed.
struct BracketResult
{
    Front upper;
    std::vector<Plan> plans;            ///< plans[i] realises upper[i] (SolveOptions::plans)
    Time fastestLower = 0;              ///< no plan has a smaller makespan
    GapProof fastestProof = GapProof::Relaxed; ///< which bound gives fastestLower
    std::vector<Cost> gapLower;         ///< per gap
    std::vector<GapProof> gapProof;     ///< per gap
    std::vector<std::vector<Cost>> gapMultipliers; ///< per gap: the multipliers of a Lagrangian proof
    /// Why an open gap is open: the exact balanced program gave up (state or
    /// work limit, or out of time), or it finished below the achieved cost
    /// but no schedule found for its configuration fits in the gap (waiting,
    /// or the heuristic scheduler missed one). Empty for closed gaps.
    enum class OpenReason : std::uint8_t { None, Incomplete, Unscheduled };
    std::vector<OpenReason> openReason;
    [[nodiscard]] bool exact() const;
    /// Assumptions the closed gaps rely on: "A1-NS" for every bound but lemma R.
    /// The bracket does not read the central flights, so this names the bounds'
    /// assumption by its first route; when the flights violate (A1-NS) and only
    /// Theorem 5.12 applies, the certificate and the command line say "T+AL"
    /// (makeBracketCertificate, kAlignedRoute).
    [[nodiscard]] std::vector<std::string> assumptions() const;
    SolveStats stats;
};

/// Certified bracket of the front of any valid instance, symmetric or not.
/// For symmetric instances prefer solveFront, which is exact.
[[nodiscard]] BracketResult solveBracket(const Instance& instance, const SolveOptions& options = {});
} // namespace zeno
