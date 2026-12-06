#pragma once

#include <zeno/instance.hpp>
#include <zeno/plan.hpp>

#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <vector>

namespace zeno
{
/// Whether the hub durations are aligned (Definition 1.8 of
/// doc/theory/exact-front.md). Cities x and y are crossed when d_x < d_y and
/// dbar_y < dbar_x: C_I and C_G rank them in opposite orders. The durations
/// are aligned when no pair of cities is crossed. Symmetric durations are
/// aligned.
struct Alignment
{
    bool aligned = true;
    std::int64_t crossedPairs = 0; ///< number of crossed pairs of cities
    /// One crossed pair (0-based), -1 when aligned: d[x] < d[y] and dbar[y] < dbar[x].
    int x = -1, y = -1;
};

/// Alignment of the durations d (to C_I) and dbar (to C_G), which must have
/// the same length, in O(n log n). It does not read the central flights.
[[nodiscard]] Alignment checkAlignment(const std::vector<Time>& d, const std::vector<Time>& dbar);

/// Which assumptions of doc/theory/exact-front.md (§1.4) the flights of an
/// instance satisfy. Every pair of central cities has a flight
/// (Instance::centralFlight); C_I and C_G have none between them.
struct FlightAssumptions
{
    /// (A1), under (S): d_ij >= d_i + d_j for every central flight. With (S),
    /// it makes the front exact by Theorems 4.4 and 4.5. False for
    /// non-symmetric durations, where (A1-NS) takes its place.
    bool a1 = false;
    /// (AΔ): dur(a, b) <= dur(a, x) + dur(x, b) whenever the three flights
    /// exist, over C_I, C_G and the central cities. With (S), it makes the
    /// front exact by Theorems 4.4 and 4.5.
    bool triangle = false;
    /// (A1-NS): d_ij >= min(d_i + d_j, dbar_i + dbar_j) for every central
    /// flight. The non-symmetric bounds but lemma R need it (Corollary 5.4),
    /// or (T) with aligned durations.
    bool a1ns = false;
    /// (T), the hub triangles (Definition 1.8): d_ij >= |d_i - d_j| and
    /// d_ij >= |dbar_i - dbar_j| for every central flight, the triangles of
    /// (AΔ) through C_I and through C_G. (AΔ) implies it.
    bool hubTriangles = false;
    /// A central flight that violates (T) (0-based cities, i < j), -1 when (T) holds.
    int shortI = -1, shortJ = -1;
    /// Alignment of the hub durations (checkAlignment).
    Alignment alignment;

    /// (A1) or (AΔ): the symmetric front is exact, and `forest` certificate
    /// gaps are sound (Theorem 4.5).
    [[nodiscard]] bool exactSymmetric() const noexcept { return a1 || triangle; }
    /// (T) with aligned durations: the hypotheses of Theorem 5.12.
    [[nodiscard]] bool alignedRoute() const noexcept { return hubTriangles && alignment.aligned; }
    /// (A1-NS), or (T) with aligned durations: every feasible plan is weakly
    /// dominated by a scheduled configuration (Theorems 5.3 and 5.12), which
    /// is what the non-symmetric bounds other than lemma R need.
    [[nodiscard]] bool schedDominated() const noexcept { return a1ns || alignedRoute(); }
};

/// Checks the assumptions in exact integer arithmetic, in O(n^3). The
/// instance must be valid (Instance::validate).
[[nodiscard]] FlightAssumptions checkFlights(const Instance& instance);

/// The work bound of Proposition 3.7 of doc/theory/exact-front.md: a lower
/// bound on the makespan of every plan, for the central flights of the
/// instance, whatever they are.
///
/// A potential gives 0 to C_I, potential[i] to central city i and phi to C_G,
/// and changes by at most the duration of the flight along every flight. Every
/// passenger must be raised by phi, a plane that ends in C_G rises by at most
/// phi more than it falls, and it flies for at most the makespan M: so
/// p * M >= (2t - p) * phi. The largest phi is the length of the shortest route
/// from C_I to C_G, with potential[i] the shortest route from C_I to i, capped
/// at phi.
struct WorkBound
{
    /// The length of the shortest route from C_I to C_G, central flights included.
    Time phi = 0;
    /// min_i (d_i + dbar_i), the shortest route through a single city. It
    /// equals phi when the central flights satisfy the hub triangles to C_I or
    /// to C_G, in particular (T): the corollary of Proposition 3.7. A
    /// certificate holds no central flights, so its checker uses this value.
    Time hubPhi = 0;
    /// W = ceil((2t - p) * phi / p): no plan has a smaller makespan.
    Time bound = 0;
    /// ceil((2t - p) * hubPhi / p), the bound of the certificate kind `work`.
    Time hubBound = 0;
    /// The potential that proves `bound`: min(shortest route from C_I to i, phi).
    std::vector<Time> potential;
};

/// ceil((2t - p) * phi / p), for 1 <= p <= t and phi >= 0.
[[nodiscard]] Time workBoundOf(Time phi, int t, int p);

/// The work bound of a valid instance, in O(n^2). It needs no assumption on
/// the central flights beyond the symmetry zeno requires of every table: the
/// hypotheses of Proposition 3.7 (in Lean, Network.IsPotential and
/// Feasible.work_bound_ceil) are checked on the potential it returns, and it
/// throws std::logic_error if one fails.
[[nodiscard]] WorkBound workBound(const Instance& instance);

// ---------------------------------------------------------------------------
// The price bound (Proposition 3.8 of doc/theory/exact-front.md)
//
// Prices mu(a, b) >= 0 on the directed flights and a denominator q >= 1 give
// the weight q c(b) - mu(a, b) to a flight a -> b, c(b) the landing cost at b
// (0 at a hub). A walk bound V(tau, x) (V(0, C_I) <= 0, V(tau + 1, x) <=
// V(tau, x), V(tau + delta, b) <= V(tau, a) + w(a, b) along every flight of
// duration delta, up to the level M) and a route bound rho (rho(C_I) <= 0,
// rho(b) <= rho(a) + mu(a, b) along every flight) prove that every feasible
// plan of makespan at most M costs at least ceil((p V(M, C_G) + t rho(C_G)) / q)
// (Feasible.price_bound_ceil). With the weights -mu, a positive p V(M, C_G) +
// t rho(C_G), or V(M, C_G) = infinity, proves that no plan has makespan at most
// M (Feasible.lt_makespan_of_price, Feasible.lt_makespan_of_top).
//
// A certificate holds no central table, so the bounds are computed and
// verified on the least table that the hub triangles (T) allow,
// max(|d_i - d_j|, |dbar_i - dbar_j|) (Network.triLower): under (T) every
// central flight lasts at least as long, and a walk bound of the shorter
// network is one of the instance (Feasible.price_bound_hub2). The solver and
// both checkers run exactly this computation (evaluatePrice).
//
// A certificate that lists central flights (its block `central`) states the
// front for the tables that agree with them, so a bound may use them: the
// kind `price-central` is the same computation on the table that gives a
// listed pair of cities its listed duration and every other pair the least
// duration that (T) allows (listedFlights; CentralCert.table in Lean). Under
// (T) a table that agrees with the entries is nowhere below it, so its walk
// bounds are walk bounds of the instance (CentralCert.priceBoundedBy_of_agrees,
// Theorem 8.13). The functions below take the listed flights as their last
// argument; without them they work on the least table, as before.
// ---------------------------------------------------------------------------

/// A price on a directed flight: locations 0 = C_I, 1..n the central cities,
/// n + 1 = C_G, as in the legs of a certificate.
struct FlightPrice
{
    int from = 0;
    int to = 0;
    std::int64_t price = 0;
    auto operator<=>(const FlightPrice&) const = default;
};

/// One use of the price bound, as a certificate states it: the level M, the
/// denominator q and the prices of the flights (a flight not listed has price 0).
struct PriceProof
{
    Time level = 0;
    std::int64_t q = 1;
    std::vector<FlightPrice> prices;
    auto operator<=>(const PriceProof&) const = default;
};

/// A flight of the least central table that (T) allows (Network.triLower):
/// every ordered pair of locations but the pairs of hubs, with the self-loop
/// of each city (duration 0), as in Network.duration of the Lean model.
struct PriceFlight
{
    int from = 0;
    int to = 0;
    Time duration = 0;
};

/// The flights of Network.triLower for the hub durations of an instance, by
/// increasing (from, to).
[[nodiscard]] std::vector<PriceFlight> triLowerFlights(const Instance& instance);

/// The flights of the table of a certificate that lists central flights
/// (CentralCert.table): as triLowerFlights, but the flights i -> j and j -> i
/// between two different cities last the duration of the first entry of
/// `listed` that names the pair, in either order, if there is one. The central
/// table of the instance is not read. With no entry it is triLowerFlights.
[[nodiscard]] std::vector<PriceFlight> listedFlights(const Instance& instance, const std::vector<CentralEntry>& listed);

/// Every pair of central cities i < j with the duration of the instance's
/// table, sorted: listed in full, they make listedFlights the instance's own
/// table.
[[nodiscard]] std::vector<CentralEntry> centralTable(const Instance& instance);

/// The checker's evaluation of one use of the price bound.
struct PriceEvaluation
{
    /// The prices are valid (locations in range, flights, no duplicates, q >= 1)
    /// and the walk and route bounds computed by dynamic programming satisfy
    /// every inequality of Network.IsWalkBound and Network.IsRouteBound.
    bool verified = false;
    std::string error;       ///< why not, when not verified
    bool reachable = false;  ///< V(M, C_G) is finite
    std::int64_t walk = 0;   ///< V(M, C_G), when reachable
    std::int64_t route = 0;  ///< rho(C_G)
    std::int64_t value = 0;  ///< p V(M, C_G) + t rho(C_G), when reachable
    /// With costs: max(0, ceil(value / q)), or kInfCost when V(M, C_G) is
    /// infinite (no plan has makespan at most M). 0 when not verified.
    Cost bound = 0;
    /// Without costs: verified, and V(M, C_G) infinite or value > 0.
    bool infeasible = false;
};

/// Evaluates a price proof on Network.triLower of the instance, as both
/// checkers do: V by dynamic programming over the times 0..level (waiting, the
/// flights of positive duration, then n + 2 Bellman-Ford rounds over the flights
/// of duration 0 inside the time layer), rho by n + 2 Bellman-Ford rounds, then
/// every inequality of the walk and route bounds checked one flight and one
/// time at a time. With `costs` the weights are q c(b) - mu(a, b) (a gap);
/// without, -mu(a, b) (the fastest point). Exact 64-bit arithmetic: an overflow
/// makes the evaluation unverified. O(level * (n + 2)^2).
///
/// With `listed`, the evaluation is on listedFlights(instance, listed), the
/// table of a certificate that lists these central flights (the kind
/// `price-central`).
///
/// With `charge` (one integer per city), the weight of a flight that lands in
/// the city x is q c(x) - mu(a, x) + charge[x]: the price bound with charges
/// on the landings (Proposition 8.14; landWeight in Lean), which evaluateSplit
/// uses for the leaves of a tree of case splits. `value` and `bound` are then
/// those of the charged weights, before the correction of the leaf. With
/// `flightCharge` (from, to, charge in `price`), the weight of a flight a -> b
/// also carries the charges of the entries that name it (an `fleaf`,
/// Proposition 8.19; flightWeight in Lean).
[[nodiscard]] PriceEvaluation evaluatePrice(const Instance& instance, const PriceProof& proof, bool costs,
                                            const std::vector<CentralEntry>& listed = {}, const std::vector<std::int64_t>* charge = nullptr,
                                            const std::vector<FlightPrice>* flightCharge = nullptr);

// ---------------------------------------------------------------------------
// Case splits on the landings of the cities (Proposition 8.14, Theorem 8.15;
// in Lean, SplitTree, treeBound and CentralCert.checkSplit_sound_listed).
//
// The price bound holds for fractional plans, so it can stay below the cost
// of every plan. The number of landings of a plan in a city is a natural
// number: a branch of a tree names a city x and a number k, and splits the
// plans into those with at most k landings in x and those with at least
// k + 1; the two cases cover every plan. A leaf closes its case, the plans
// whose landings are in a box (a range lo..hi per city, hi possibly absent),
// by a price bound whose weights carry a charge ch(x) on every flight that
// lands in x: for every plan of makespan at most the level,
//   p V(M, C_G) + t rho(C_G) <= q cost + sum_x ch(x) landings(x),
// and for a plan of the box ch(x) landings(x) <= ch(x) k(x), with k(x) = hi(x)
// if ch(x) >= 0 and lo(x) otherwise (a city with ch(x) > 0 needs an upper
// end). The bound of a leaf is ceil((p V + t rho - sum_x ch(x) k(x)) / q), and
// the bound of a tree is the least bound of its leaves.
// ---------------------------------------------------------------------------

/// A tree of case splits. A leaf: the denominator, the charges (city 0-based,
/// charge), the prices. A branch: the city (0-based), k, and two children: the
/// plans with at most k landings in the city, then those with at least k + 1.
/// With `flight` (Proposition 8.19 and Theorem 8.20; `fleaf` and `fbranch` in
/// the text and in Lean): a leaf also charges the flights listed in
/// `fcharges` (from, to, charge; locations 0..n+1), each charge times the
/// number of legs of the plan from `from` to `to`; a branch splits on the
/// number of legs from `from` to `to` instead of the landings of a city.
struct SplitTree
{
    bool leaf = true;
    bool flight = false;
    std::int64_t q = 1;
    std::vector<std::pair<int, std::int64_t>> charges;
    std::vector<FlightPrice> fcharges; ///< with `flight`, on a leaf: the charge in `price`
    std::vector<FlightPrice> prices;
    int city = 0;
    int from = 0, to = 0; ///< with `flight`, on a branch
    std::int64_t k = 0;
    std::vector<SplitTree> children;
};

/// One use of a tree of case splits, as a certificate states it (the kind `split`).
struct SplitProof
{
    Time level = 0;
    SplitTree tree;
};

/// The checker's evaluation of a tree of case splits.
struct SplitEvaluation
{
    bool verified = false;  ///< every leaf verifies (evaluatePrice on the charged weights, q >= 1, a city with a positive charge has an upper end)
    std::string error;      ///< why not, when not verified
    Cost bound = 0;         ///< the least bound of the leaves (kInfCost if none is finite); 0 when not verified
    int leaves = 0;         ///< number of leaves
    int depth = 0;          ///< longest chain of branches
};

/// Evaluates a tree of case splits on listedFlights(instance, listed) (the
/// least table that (T) allows without entries), as both checkers do
/// (treeBound in Lean): the box of all plans at the root, restricted at each
/// branch, and at each leaf evaluatePrice with the leaf's charges. Exact 64-bit
/// arithmetic: an overflow makes the evaluation unverified.
[[nodiscard]] SplitEvaluation evaluateSplit(const Instance& instance, const SplitProof& proof, const std::vector<CentralEntry>& listed = {});

/// Limits of the price search of the solver (searchPrices).
struct PriceSearchOptions
{
    /// Supergradient iterations at most.
    int iterations = 1000;
    /// Work budget of the ascent of one search, in flight relaxations of its
    /// dynamic program ((level / g + 1) * flights per iteration, g the gcd of
    /// the hub durations): the iterations are cut to fit, and a level that does
    /// not fit `minIterations` iterations is skipped. Measured at 1.3 to 2 ns
    /// per relaxation (Apple M-series, -O3), so at most about 0.2 s per search.
    std::uint64_t work = 100'000'000;
    int minIterations = 50;
    /// The verified evaluations (evaluatePrice, (level + 1) * flights each,
    /// measured at 2.5 to 4.5 ns per unit) of one search stop when they have
    /// used this much.
    std::uint64_t evaluationWork = 50'000'000;
    /// A level with (level + 1) * flights above this is skipped, so that a
    /// certificate's checks stay small: the C++ checker evaluates about 3e8
    /// units per second and the Lean checker about 1.5e7, so a use costs the
    /// Lean checker at most about 0.3 s.
    std::uint64_t verifyWork = 4'000'000;
    /// Denominators tried, in order, when the real prices reach the target.
    std::vector<std::int64_t> denominators{1, 2, 3, 4, 6, 8, 12};
    /// Solve the linear program of the prices first (solvePriceProgram), and
    /// run the ascent only if the program stops without a verdict. Off, the
    /// search is the ascent alone, as it was before the program (switch
    /// price-program).
    bool program = true;
    /// Work budget of the program of one search, in the units of
    /// PriceProgram::work. It does not read the clock, so a run is
    /// reproducible. Measured at about 0.5 ns per unit (Apple M-series, -O3):
    /// at most about 0.1 s per search.
    std::uint64_t programWork = 200'000'000;
    /// The program's prices are fractions: the least denominator up to this
    /// one that makes them all integers is tried first, then `denominators`.
    std::int64_t maxDenominator = 1000;
};

/// Outcome of the linear program of the prices (solvePriceProgram).
struct PriceProgram
{
    std::optional<PriceProof> proof; ///< verified prices that reach the target, if found
    bool ran = false;                ///< false: the level is beyond the size caps, or the program does not fit its budget
    /// The program was solved to its optimum and the optimum does not reach
    /// the target: no prices do, up to the floating-point arithmetic of the
    /// program. It is a reason to stop searching, not a statement about the instance.
    bool finished = false;
    /// With a target, when the program was solved to its optimum: that optimum,
    /// the best price bound at the level in real prices, in floating point. Every
    /// plan within the level costs at least this much, up to the arithmetic of
    /// the program: it is a direction for a search (ThreadTarget::costFloor), not
    /// a bound that anything states.
    std::optional<double> optimum;
    int pivots = 0;                  ///< simplex pivots
    int evaluations = 0;             ///< verified evaluations (evaluatePrice) run
    /// Work done: per pivot, twice the square of the number of rows, and the
    /// flight relaxations of its dynamic program when a walk or a route is
    /// priced ((level / g + 1) * flights, g the gcd of the hub durations); the
    /// cube of the number of rows per factorisation of the basis.
    std::uint64_t work = 0;
};

/// The linear program whose optimum is the best price bound of Proposition
/// 3.8 at a level: maximise p minwalk(c - mu) + t minroute(mu) over the prices
/// mu >= 0 (without a target, minimise the prices p planes can collect on
/// their walks when every route costs a passenger at least 1: below t, no
/// plan has makespan at most the level), on Network.triLower with the times divided by the
/// gcd of the hub durations. It is solved in its column form: p units of
/// planes over walks from C_I at time 0 to C_G by the level, t units of
/// passengers over routes, every flight carrying at most as many passengers as
/// planes; a walk or a route enters the basis when the dynamic program of the
/// walks or the shortest route finds one of negative reduced cost (a revised
/// simplex in floating point, with a dense inverse of the basis, and the
/// right-hand sides of the flights perturbed against cycling). The prices are
/// the dual values of the flights. Whenever their real value reaches the goal,
/// they are scaled by a denominator (the least one up to
/// PriceSearchOptions::maxDenominator that makes them integers, then
/// PriceSearchOptions::denominators), rounded, and evaluated by evaluatePrice:
/// a proof is returned only if that exact evaluation reaches the target, so
/// the floating-point arithmetic of the program decides what is tried and
/// nothing else. A proof with a denominator up to 12 is returned at once;
/// with a larger one the program goes on to its optimum and returns the proof
/// of the least denominator it met. Deterministic: no clock, no random number.
/// The instance must be valid.
///
/// With `listed`, the program and its evaluations are on listedFlights(instance,
/// listed), and the times are divided by the gcd of the hub durations and of
/// the listed durations.
[[nodiscard]] PriceProgram solvePriceProgram(const Instance& instance, Time level, std::optional<Cost> target,
                                             const PriceSearchOptions& options = {}, const std::vector<CentralEntry>& listed = {});

/// The linear programs of the gaps of one instance, solved one after the other.
/// A program with a target starts from the basis that the program before it
/// reached, when that one had a target and a level not above its own: the
/// walks of a lower level are walks of this one and the rows are the same, so
/// that basis is feasible, and the gaps of a front differ by a few time units.
/// Without it (the first program, the fastest point, a lower level) the
/// program starts as solvePriceProgram does. The result of a call therefore
/// depends on the calls before it, and on nothing else. The instance must
/// outlive the object.
class PricePrograms
{
public:
    /// With `listed`, the programs are on listedFlights(instance, listed).
    explicit PricePrograms(const Instance& instance, const PriceSearchOptions& options = {}, const std::vector<CentralEntry>& listed = {});
    ~PricePrograms();
    PricePrograms(PricePrograms&&) noexcept;
    PricePrograms& operator=(PricePrograms&&) noexcept;

    /// As solvePriceProgram, within `work` units of PriceProgram::work
    /// (PriceSearchOptions::programWork is not read).
    [[nodiscard]] PriceProgram solve(Time level, std::optional<Cost> target, std::uint64_t work);

private:
    struct State;
    std::unique_ptr<State> state_;
};

/// Outcome of one price search.
struct PriceSearch
{
    std::optional<PriceProof> proof; ///< verified prices that reach the target, if found
    bool skipped = false;            ///< the level is beyond the size caps: nothing was tried
    int iterations = 0;              ///< supergradient iterations run
    int evaluations = 0;             ///< verified evaluations (evaluatePrice) run, by the program and by the ascent
    bool program = false;            ///< the linear program ran (PriceProgram::ran)
    bool byProgram = false;          ///< the proof is the program's
    bool programFinished = false;    ///< PriceProgram::finished: the ascent was not run
    std::optional<double> optimum;   ///< PriceProgram::optimum
    int pivots = 0;                  ///< simplex pivots of the program
};

/// The solver's search for prices. First the linear program of the prices
/// (solvePriceProgram, unless PriceSearchOptions::program is off): its proof
/// is returned, and if it finishes without one nothing else is tried. If it
/// stops without a verdict (its work budget, or prices that no denominator
/// rounds to a proof), or if it is off: projected supergradient ascent with
/// Polyak steps on real prices of p minwalk(c - mu) + t minroute(mu) (or of
/// p minwalk(-mu) + t minroute(mu) without a target), on Network.triLower with
/// the times divided by the gcd of the hub durations; whenever the real value
/// reaches the goal, the prices are scaled by each denominator, rounded, and
/// evaluated by evaluatePrice. With a target, the proof's bound reaches it; without,
/// the proof shows that no plan has makespan at most `level`. Prices of flights of
/// duration 0 stay at most q c(b) (0 without a target), so that no cycle of
/// duration 0 has negative weight. The instance must be valid.
[[nodiscard]] PriceSearch searchPrices(const Instance& instance, Time level, std::optional<Cost> target,
                                       const PriceSearchOptions& options = {});
} // namespace zeno
