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
} // namespace zeno
