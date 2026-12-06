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
    Odd,       ///< one plane only: the cheapest odd multiset of 2t - 1 landings of crossing
               ///< weight d + dbar within the level (E_odd, zeno/no_handover.hpp). Needs
               ///< the hub triangles through C_I, (H): Corollary 5.18. It needs neither
               ///< (A1-NS) nor aligned durations, and it is exact: the bracket of
               ///< solveOnePlane has no other kind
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
/// the configurations the refinement schedules, and, with a central table
/// that violates (A1-NS), run configurations for t = p + 1 (`run` below) and
/// thread configurations for t >= p + 2 (`thread` below), so every point is a
/// real plan and the true front weakly dominates it.
/// For the gap between upper[i] and upper[i + 1], gapLower[i] is a lower
/// bound on the cost of every plan with makespan < upper[i + 1].makespan; the
/// gap is closed when it reaches upper[i].cost. The front is exact when the
/// fastest makespan is certified and every gap is closed.
///
/// The fastest makespan has two families of bounds. `fastestLower` is the
/// largest bound of the kinds of GapProof, named by `fastestProof`; like the
/// gaps, it needs schedulable domination unless it is Relaxed. `work` is the
/// work bound of Proposition 3.7 for the central flights of the instance,
/// which needs no assumption on the central flights beyond the symmetry zeno
/// requires of every table. The fastest makespan is certified when the fastest
/// achieved point reaches one of the two (and the first holds for the
/// instance).
///
/// The price bound of Proposition 3.8 is the last resort, on a non-symmetric
/// instance whose central flights satisfy the hub triangles (T) (switch
/// price-bound): for every gap that no bound holding for the central flights
/// certifies (lemma R, or a GapProof other than Open under schedulable
/// domination), and for the fastest point when neither those bounds nor the
/// work bound certify it, searchPrices looks for prices whose bound, verified
/// on the least table that (T) allows, reaches the cost of the point before
/// the gap (or shows that no plan is faster than the fastest point). It reads
/// the central flights only through (T), and it never adds a point. Like the
/// refinement, it does not start a search once SolveOptions::refineSeconds
/// has run out. The linear programs of the prices come first (switch
/// price-program; PricePrograms in zeno/flights.hpp), one after the other on
/// one thread, within SolveOptions::priceProgramWork; the supergradient ascent
/// then runs on the gaps that the programs left without a verdict.
///
/// What is still uncertified then goes to the linear program of the prices
/// on the instance's own central table (switch price-central): the same
/// bound, with the real durations of the central flights in place of the
/// least ones that (T) allows. Prices found there are verified by
/// evaluatePrice on the central flights that the bound relies on
/// (`priceCentral`: found by dropping, pair after pair, every flight without
/// which all those bounds still verify), and a certificate lists these
/// flights: the front is then exact for the central tables that agree with
/// them and satisfy (T) (Theorem 8.13), not for every table under (T).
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
    /// Per gap: prices whose bound (Proposition 3.8) reaches upper[i].cost below
    /// upper[i + 1].makespan, when the gap needed them and the search found them.
    std::vector<std::optional<PriceProof>> gapPrice;
    /// Prices that prove that no plan is faster than the fastest point, when it needed them.
    std::optional<PriceProof> fastestPrice;
    /// Per gap: a tree of case splits on the landings of the cities whose bound
    /// (Proposition 8.14, evaluateSplit on the least table that (T) allows)
    /// reaches upper[i].cost below upper[i + 1].makespan, when no bound that
    /// holds for these flights and no price certifies the gap and such a tree
    /// was given (applySplits). The solver does not search for trees.
    std::vector<std::optional<SplitProof>> gapSplit;
    /// Gap i is certified by a tree of case splits.
    [[nodiscard]] bool bySplit(std::size_t i) const { return i < gapSplit.size() && gapSplit[i].has_value(); }
    /// Per gap: the prices of gapPrice[i] are verified on the listed central
    /// flights `priceCentral` (the certificate kind `price-central`), not on
    /// the least table that (T) allows. Empty or 0 otherwise.
    std::vector<char> gapPriceCentral;
    /// The same for fastestPrice.
    bool fastestPriceCentral = false;
    /// The central flights on which those prices are verified, with the
    /// durations of the instance's table, sorted, each pair once (i < j): the
    /// flights that the plans of the achieved points fly, and those the bounds
    /// rely on. Empty when no price is verified on listed flights. A
    /// certificate lists exactly these (makeBracketCertificate).
    std::vector<CentralEntry> priceCentral;
    /// Some price bound is verified on the listed central flights.
    [[nodiscard]] bool usesPriceCentral() const;
    /// What the price search did, for --stats.
    struct PriceStats
    {
        bool searched = false;        ///< (T) holds, the instance is non-symmetric and the switch is on
        int gapsTried = 0;            ///< gaps that needed a bound and were searched
        int gapsCertified = 0;        ///< of which certified by prices
        int gapsSkipped = 0;          ///< gaps that needed a bound, beyond the size caps
        bool fastestTried = false;    ///< the fastest point needed a bound and was searched
        bool fastestCertified = false;
        bool fastestSkipped = false;
        int outOfTime = 0;            ///< targets not searched: --refine-seconds had run out
        std::uint64_t iterations = 0; ///< supergradient iterations, over all searches
        std::uint64_t evaluations = 0; ///< verified evaluations, over all searches
        /// The linear program of the prices (switch price-program), over all
        /// searches, the fastest point included: searches where it ran, those
        /// it certified, those it finished without prices (the ascent is then
        /// not run), those it left without a verdict, and its simplex pivots.
        int programSearches = 0;
        int programCertified = 0;
        int programWithoutPrices = 0;
        int programUnfinished = 0;
        std::uint64_t pivots = 0;
        double seconds = 0;
        /// A gap or a fastest point whose prices come from the program on the
        /// instance's table and verify on the least table as well is counted in
        /// gapsCertified or fastestCertified above, and has the kind `price`.
        /// The programs on the instance's central table (switch price-central):
        /// whether they were tried (some target was left, and the table is not
        /// the least one), the targets given to them and those they certified,
        /// their pivots and evaluations, the evaluations of the search for the
        /// flights to list, the pairs of central cities, those listed for the
        /// bounds alone, and the time (not counted in `seconds`).
        bool centralSearched = false;
        int centralGapsTried = 0;
        int centralGapsCertified = 0;
        bool centralFastestTried = false;
        bool centralFastestCertified = false;
        std::uint64_t centralPivots = 0;
        std::uint64_t centralEvaluations = 0;
        std::uint64_t centralListEvaluations = 0;
        int centralPairs = 0;
        int centralListed = 0;
        double centralSeconds = 0;
    } price;
    std::vector<GapBounds> gapBounds; ///< per gap: every bound computed
    /// The run configurations (zeno/run_configs.hpp; switch run-configs): for
    /// t = p + 1, two planes or more and a central table that violates
    /// (A1-NS), plans that may fly between central cities are added to the
    /// achieved points when no achieved point weakly dominates them. Each is
    /// simulated (checkPlan with CentralLegs::Allow). They add points and no
    /// bound: the gaps and the fastest point are certified by the bounds
    /// above, or not at all.
    struct RunStats
    {
        bool applied = false;         ///< the instance qualifies and the switch is on
        std::uint64_t timetables = 0; ///< timetables solved by the enumeration
        bool complete = true;         ///< the enumeration finished within SolveOptions::runWork
        int routeCities = 0;          ///< every return route through at most this many cities was enumerated
        std::uint64_t rejected = 0;   ///< plans dropped because the simulation did not confirm their point (expected 0)
    } run;
    std::vector<char> runPoint;       ///< per point of `upper`: its plan is that of a run configuration
    /// The thread configurations (zeno/thread_configs.hpp; switch
    /// thread-configs): for t >= p + 2 and a central table that violates
    /// (A1-NS), plans that may fly between central cities are searched where a
    /// better plan can still be: below the fastest point if no bound certifies
    /// it, and in the gaps that no bound holding for these central flights
    /// certifies. The search comes after every bound; when it adds points, the
    /// bounds are computed again on the new gaps. Each plan is simulated
    /// (checkPlan with CentralLegs::Allow). They add points and no bound: a
    /// search that finds nothing certifies nothing.
    struct ThreadStats
    {
        bool applied = false;         ///< the instance qualifies and the switch is on
        bool searched = false;        ///< something was uncertified: the search ran
        bool fastestTarget = false;   ///< the fastest point was uncertified: faster plans were looked for
        int gapTargets = 0;           ///< uncertified gaps in which plans were looked for
        std::uint64_t routeSets = 0;  ///< sets of return routes whose blocks were searched
        std::uint64_t timetables = 0; ///< timetables solved, relaxed and exact
        std::uint64_t work = 0;       ///< units of SolveOptions::threadWork used
        bool complete = true;         ///< the search finished within its limits
        int routeCities = 0;          ///< every set of return routes through at most this many cities in total was searched to its end
        std::uint64_t setsCut = 0;    ///< sets of routes left unfinished at SolveOptions::threadSetWork
        bool workCut = false;         ///< the search stopped at SolveOptions::threadWork
        std::uint64_t rejected = 0;   ///< plans dropped because the simulation did not confirm their point (expected 0)
        double seconds = 0;           ///< the search and the bounds computed again after it
    } thread;
    /// What the refinement of the open gaps did (step 3 of solveBracket), for
    /// --stats: how often each bound ran and its time. The times add up the
    /// work of every thread (with --threads 1, wall time); `seconds` is the
    /// wall time of the whole refinement.
    struct RefineStats
    {
        int rounds = 0;                        ///< rounds of the refinement
        std::uint64_t lagrangianRuns = 0;      ///< levels where the Lagrangian bound ran
        std::uint64_t lagrangianIterations = 0;///< its subgradient steps, in all
        std::uint64_t balancedRuns = 0;        ///< levels where the balanced program ran
        std::uint64_t balancedIncomplete = 0;  ///< of these, those that gave up (limits or time)
        std::uint64_t balancedTimedOut = 0;    ///< of these, those that gave up at --refine-seconds
        std::uint64_t schedules = 0;           ///< balanced optima scheduled (scheduleRoles)
        std::uint64_t searches = 0;            ///< gap searches run (searchGap)
        double lagrangianSeconds = 0, balancedSeconds = 0, scheduleSeconds = 0, searchSeconds = 0;
        double seconds = 0;
    } refinement;
    std::vector<char> threadPoint;    ///< per point of `upper`: its plan is that of a thread configuration
    std::vector<char> centralFlights; ///< per point of `upper`: its plan flies between two central cities
    /// Some point's plan flies between central cities. A certificate holds no
    /// central flights, so it cannot state such a plan (makeBracketCertificate
    /// throws).
    [[nodiscard]] bool fliesCentral() const;
    [[nodiscard]] bool exact() const;
    /// The result is the exact front of one plane (solveOnePlane): the fastest
    /// point and every gap are certified by GapProof::Odd, under (H).
    [[nodiscard]] bool onePlane() const;
    /// Assumptions the closed gaps rely on: "H" for a one-plane result;
    /// otherwise "A1-NS" for every bound but lemma R.
    /// The bounds of the bracket other than the work bound do not read the
    /// central flights, so this names their assumption by its first route; when
    /// the flights violate (A1-NS) and only Theorem 5.12 applies, the
    /// certificate and the command line say "T+AL" (makeBracketCertificate,
    /// kAlignedRoute). The work bound needs none.
    [[nodiscard]] std::vector<std::string> assumptions() const;
    SolveStats stats;
};

/// What GapProof::Odd relies on: the hub triangles through C_I, (H):
/// d_c(i, j) >= |d_i - d_j| for every central flight (hubTrianglesCI,
/// zeno/no_handover.hpp). The token of the certificate kind `odd`
/// (doc/certificate-format.md); the Lean checker reads the same token
/// (Cert2.checkOdd_sound, Theorem 8.11).
inline constexpr const char* kHubTrianglesCI = "H";

/// Whether solveBracket takes the one-plane route for this instance: one
/// plane, and central flights that satisfy (H), as the default table does.
[[nodiscard]] bool onePlaneRoute(const Instance& instance);

/// The exact front of an instance with one plane whose central flights
/// satisfy (H), whatever dbar (aligned or crossed, with or without (A1-NS)):
/// by Corollary 5.18 it is the front of the odd multisets of 2t - 1 landings,
/// a landing at x weighing d_x + dbar_x, which solveNoHandover computes. The
/// result has the shape of a bracket whose fastest point and gaps are all
/// closed by GapProof::Odd; `gapBounds` holds lemma R and the role relaxation,
/// for the statistics. Throws
/// std::invalid_argument unless onePlaneRoute(instance).
[[nodiscard]] BracketResult solveOnePlane(const Instance& instance, const SolveOptions& options = {});

/// Certified bracket of the front of any valid instance, symmetric or not.
/// For symmetric instances prefer solveFront, which is exact. With one plane
/// and central flights that satisfy (H) it is solveOnePlane's exact front
/// (switch one-plane).
[[nodiscard]] BracketResult solveBracket(const Instance& instance, const SolveOptions& options = {});

/// Case splits found outside the solver (zeno --splits; experiments/E22_split):
/// every gap of `result` that no bound holding for these central flights and no
/// price certifies gets the first tree of `proofs` at its level, M_{i+1} - 1,
/// that evaluateSplit verifies on the least table that (T) allows with a bound
/// of at least upper[i].cost. Nothing is done unless the central flights
/// satisfy the hub triangles (T), which the kind `split` needs. A tree that
/// does not verify or does not reach the cost is ignored: the gap stays as it
/// was. Returns the number of gaps certified this way.
std::size_t applySplits(const Instance& instance, BracketResult& result, const std::vector<SplitProof>& proofs);
} // namespace zeno
