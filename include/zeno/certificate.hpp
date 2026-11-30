#pragma once

#include <zeno/instance.hpp>
#include <zeno/plan.hpp>
#include <zeno/solve.hpp>

#include <iosfwd>
#include <string>
#include <vector>

namespace zeno
{
/// How a checker establishes a lower bound (doc/certificate-format.md).
enum class GapBound
{
    Relaxed,    ///< recompute L at the level (lemma R; no assumption on central flights)
    Forest,     ///< recompute E with the link-forest DP (symmetric; needs (A1) or (AΔ):
                ///< Theorems 4.4 and 4.5, under the hub triangles both imply)
    Roles,      ///< v2: recompute the role relaxation (needs A1-NS or T+AL)
    Lagrangian, ///< v2: evaluate the Lagrangian bound at the listed multipliers (needs A1-NS or T+AL)
    Balanced,   ///< v2: rerun the exact balanced role program (needs A1-NS or T+AL)
    Search,     ///< v2: rerun the exhaustive search over role configurations with exact
                ///< schedules (needs A1-NS or T+AL)
    Closed,     ///< fastest point only: the closed form 2 d_min ceil(s / p) (symmetric)
};

/// A front certificate. Version 1 covers symmetric instances with `relaxed`
/// and `forest` gaps and the closed-form fastest point; version 2 adds
/// non-symmetric instances, the kinds roles / lagrangian / balanced, and a
/// `fastest` line naming the bound that rules out faster plans.
struct Certificate
{
    int version = 1;
    Instance instance;
    std::vector<std::string> assumptions; ///< e.g. "S", "A1" (or "A1|AD"), "A1-NS", "T+AL"
    Front front;                          ///< by increasing makespan
    std::vector<Plan> plans;              ///< plans[i] realises front[i]
    std::vector<GapBound> gaps;           ///< gaps[i] for the gap between points i and i + 1
    std::vector<std::vector<Cost>> multipliers; ///< v2: per gap, per original city, for Lagrangian gaps
    GapBound fastest = GapBound::Closed;  ///< v2: the bound below the fastest point
};

/// What `forest` gaps rely on: the central flights satisfy (A1) or the
/// triangle inequality (AΔ). Both imply the hub triangles (H), so by Theorem 4.4
/// E is then a lower bound for every plan.
/// checkCertificate reports this token, and accepts it in a certificate as a
/// synonym of "A1", the token that certificates list for forest gaps: the Lean
/// checker reads "A1", and is proved sound under (A1) (Cert.check_sound_A1)
/// and under (AΔ) (Cert.check_sound_ATri).
inline constexpr const char* kA1OrTriangle = "A1|AD";

/// What the bounds `roles`, `lagrangian`, `balanced` and `search` rely on when
/// the central flights violate (A1-NS): Theorem 5.12, that is, the hub
/// triangles (T) for aligned durations. The two halves are not treated alike.
/// A certificate holds the durations, so checkCertificate tests alignment and
/// rejects a certificate that lists the token with a crossed pair of cities.
/// It does not hold the central flights, so (T) is an assumption, reported
/// under CertificateCheck::relied as "A1-NS" is. The Lean checker reads the
/// same token with the same meaning (Cert2.check_sound_aligned).
inline constexpr const char* kAlignedRoute = "T+AL";

/// The gap kinds of a symmetric front: `relaxed` when L already reaches the
/// cost of the gap (sound whatever the central flights), `forest` otherwise.
[[nodiscard]] std::vector<GapBound> symmetricGaps(const Instance& instance, const Front& front);

/// The certificate of a solved front (requires SolveOptions::plans), with
/// the gaps of symmetricGaps. When a gap is `forest`, it lists "A1" if the
/// central flights satisfy (A1) or (AΔ), as the default and metric tables do,
/// and throws std::invalid_argument if they satisfy neither (Example 4.7).
[[nodiscard]] Certificate makeCertificate(const Instance& instance, const SolveResult& result);

struct BracketResult;
/// Version 2 certificate of an exact non-symmetric bracket (requires
/// BracketResult::exact() and SolveOptions::plans); throws
/// std::invalid_argument otherwise. When a bound other than lemma R is used,
/// it lists "A1-NS" if the central flights satisfy (A1-NS), "T+AL" if they
/// violate it but satisfy the hub triangles (T) and the durations are aligned
/// (Theorem 5.12), and throws if neither holds.
[[nodiscard]] Certificate makeBracketCertificate(const Instance& instance, const BracketResult& result);

void writeCertificate(std::ostream& out, const Certificate& certificate);
/// Throws std::runtime_error with the line number on a syntax error.
[[nodiscard]] Certificate readCertificate(std::istream& in);

struct CertificateCheck
{
    bool ok = false;
    std::vector<std::string> errors;  ///< every failed obligation
    std::vector<std::string> relied; ///< assumptions the accepted obligations needed
};

/// Reference checker: verifies the four obligations of the format, and rejects
/// an assumption other than "S", "A1", "A1|AD", "A1-NS" and "T+AL", "S" listed
/// for non-symmetric durations, and "T+AL" listed for durations that are not
/// aligned. The bounds `roles`, `lagrangian`, `balanced` and `search` need
/// "A1-NS" or "T+AL"; the report relies on "A1-NS" when it is listed, and on
/// "T+AL" otherwise. It uses the
/// library's dynamic programs for the gap bounds, so it is a consistency check
/// of the solver, not an independent proof; the Lean checker is.
[[nodiscard]] CertificateCheck checkCertificate(const Certificate& certificate);
} // namespace zeno
