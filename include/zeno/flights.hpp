#pragma once

#include <zeno/instance.hpp>

#include <cstdint>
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
/// the instance: the hypotheses of Proposition 3.7 (in Lean,
/// Network.IsPotential and Feasible.work_bound_ceil) are checked on the
/// potential it returns, and it throws std::logic_error if one fails.
[[nodiscard]] WorkBound workBound(const Instance& instance);
} // namespace zeno
