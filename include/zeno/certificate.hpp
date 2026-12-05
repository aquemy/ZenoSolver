#pragma once

#include <zeno/flights.hpp>
#include <zeno/instance.hpp>
#include <zeno/plan.hpp>
#include <zeno/solve.hpp>

#include <iosfwd>
#include <optional>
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
    Work,       ///< v2, fastest point only: the work bound ceil(s min_i (d_i + dbar_i) / p) of
                ///< Proposition 3.7 (needs T or T+AL)
    Price,      ///< v2, gaps and fastest point: the price bound of Proposition 3.8 at the
                ///< listed level, denominator and prices, verified on the least central table
                ///< that (T) allows (evaluatePrice; needs T or T+AL)
    PriceCentral, ///< v2, gaps and fastest point, with a `central` block only: the price bound
                ///< verified on the listed central flights (the listed duration for a listed
                ///< pair of cities, the least duration that (T) allows for the others;
                ///< evaluatePrice with the entries; needs T or T+AL; Theorem 8.13)
    Split,      ///< v2, gaps only: a tree of case splits on the numbers of landings in the
                ///< cities, each leaf closed by a price bound with charges on the landings,
                ///< verified on the listed central flights if any and on the least table that
                ///< (T) allows otherwise (evaluateSplit; needs T or T+AL; Theorem 8.15)
    Odd,        ///< v2, gaps and fastest point, one plane only: the cheapest multiset of 2t - 1
                ///< landings of crossing weight d + dbar within the level (Corollary 5.18;
                ///< needs H, the hub triangles through C_I, and p = 1, which a checker tests)
};

/// A front certificate. Version 1 covers symmetric instances with `relaxed`
/// and `forest` gaps and the closed-form fastest point; version 2 adds
/// non-symmetric instances, the kinds roles / lagrangian / balanced / search /
/// price, and a `fastest` line naming the bound that rules out faster plans,
/// which may be `work` or `price`.
struct Certificate
{
    int version = 1;
    Instance instance;
    std::vector<std::string> assumptions; ///< e.g. "S", "A1" (or "A1|AD"), "A1-NS", "T+AL", "T"
    Front front;                          ///< by increasing makespan
    std::vector<Plan> plans;              ///< plans[i] realises front[i]
    std::vector<GapBound> gaps;           ///< gaps[i] for the gap between points i and i + 1
    std::vector<std::vector<Cost>> multipliers; ///< v2: per gap, per original city, for Lagrangian gaps
    GapBound fastest = GapBound::Closed;  ///< v2: the bound below the fastest point
    std::vector<PriceProof> gapPrices;    ///< v2: per gap, the level, q and prices of a `price` or `price-central` gap (empty otherwise)
    PriceProof fastestPrice;              ///< v2: the level, q and prices of `fastest price` or `fastest price-central`
    std::vector<SplitProof> gapSplits;    ///< v2: per gap, the level and the tree of a `split` gap (empty otherwise; may be shorter than `gaps` when no gap has the kind)
    /// v2: the central flights that the plans fly and those that the bounds
    /// of the kind `price-central` rely on (the block `central`), each pair of
    /// cities once, i < j. Empty for a certificate whose plans fly hub flights
    /// only and whose price bounds are verified on the least table, which is
    /// then written and checked as before. With entries, an accepted
    /// certificate states the front for every central table that satisfies
    /// the listed assumptions and agrees with them (in Lean,
    /// CentralCert.check_sound_listed, Theorem 8.12, and
    /// CentralCert.checkPrice_sound_listed, Theorem 8.13, when a bound has
    /// the kind `price-central`).
    std::vector<CentralEntry> central;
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

/// What the bound `work` on the fastest point relies on: the hub triangles
/// (T), without alignment. Under (T) the shortest route from C_I to C_G
/// crosses a single city, so the work bound of Proposition 3.7 is
/// ceil(s min_i (d_i + dbar_i) / p), which a checker recomputes from the
/// durations. (T) is a property of the central flights, which a certificate
/// does not hold: it is an assumption, reported under CertificateCheck::relied.
/// The token asks nothing of the durations, so no checker has anything to
/// test. "T+AL" states (T) as well, so `work` is accepted under it too. The
/// name is the first half of "T+AL"; both readers compare whole tokens, so the
/// two cannot be confused. The Lean checker reads the same token with the same
/// meaning (Cert2.check_sound_work, Cert2.check_sound_listed).
///
/// The kind `price` (gaps and fastest point) relies on (T) as well: its walk and
/// route bounds are verified on the least central table that (T) allows, and a
/// walk bound of a network with shorter flights is one of every table under (T)
/// (Feasible.price_bound_hub2). It needs "T" or "T+AL" (Cert2.check_sound_price).
inline constexpr const char* kHubTriangles = "T";

/// The gap kinds of a symmetric front: `relaxed` when L already reaches the
/// cost of the gap (sound whatever the central flights), `forest` otherwise.
[[nodiscard]] std::vector<GapBound> symmetricGaps(const Instance& instance, const Front& front);

/// The relaxation L on one gap of a symmetric front, for statistics (zeno
/// --stats-json, doc/stats-json.md). The gap between points i and i + 1 covers
/// the levels T_i .. T_{i+1} - 1 (T = makespan / 2g), on which E = cost_i.
struct SymmetricGapStats
{
    GapBound kind = GapBound::Relaxed; ///< as symmetricGaps: Relaxed iff relaxation >= cost_i
    Time level = 0;                    ///< T_{i+1} - 1, the level the certificate checks
    Cost relaxation = 0;               ///< L(level), recomputed as the certificate's `relaxed` bound
    Time levels = 0;                   ///< T_{i+1} - T_i
    Time levelsBelow = 0;              ///< levels T of the gap with L(T) < cost_i
};

/// One SymmetricGapStats per gap of a symmetric front (solveFront), by the
/// certificate's `relaxed` bound: L recomputed from the instance, not read from
/// the solver. L is non-increasing in T, so the levels below the front form a
/// suffix of the gap, found by bisection. Gaps run on `threads` threads (0:
/// hardware concurrency).
[[nodiscard]] std::vector<SymmetricGapStats> symmetricGapStats(const Instance& instance, const Front& front, unsigned threads = 0);

/// The certificate of a solved front (requires SolveOptions::plans), with
/// the gaps of symmetricGaps. When a gap is `forest`, it lists "A1" if the
/// central flights satisfy (A1) or (AΔ), as the default and metric tables do,
/// and throws std::invalid_argument if they satisfy neither (Example 4.7).
[[nodiscard]] Certificate makeCertificate(const Instance& instance, const SolveResult& result);

struct BracketResult;
/// Version 2 certificate of an exact non-symmetric bracket (requires
/// BracketResult::exact() and SolveOptions::plans); throws
/// std::invalid_argument otherwise. When a bound other than lemma R and the
/// work bound is used, it lists "A1-NS" if the central flights satisfy
/// (A1-NS), "T+AL" if they violate it but satisfy the hub triangles (T) and
/// the durations are aligned (Theorem 5.12), and throws if neither holds.
///
/// The fastest point keeps the bound the bracket found whenever that bound
/// holds for the instance, so the certificates of instances that needed no
/// work bound are unchanged. Otherwise, if the fastest point is the work
/// bound, its kind is `work`: the certificate lists "T" (unless it lists
/// "T+AL") when the central flights satisfy (T), and none is written when they
/// do not, since a checker could not recompute the bound without them.
/// Otherwise, if prices certify it (BracketResult::fastestPrice), its kind is
/// `price`. A gap that the bracket certified by prices (BracketResult::gapPrice)
/// has the kind `price`; the prices are found only under (T), and the
/// certificate then lists "T" unless it lists "T+AL".
///
/// A one-plane result (BracketResult::onePlane, from solveOnePlane) gives the
/// kind `odd` to the fastest point and to every gap, and lists "H" alone
/// (with "S" for symmetric durations).
///
/// When the plan of a point flies between two central cities (a run
/// configuration, BracketResult::fliesCentral), the certificate lists those
/// flights with the durations of the instance's table (Certificate::central).
///
/// A gap or a fastest point whose prices are verified on listed central
/// flights (BracketResult::gapPriceCentral, fastestPriceCentral) has the kind
/// `price-central`, and the certificate lists BracketResult::priceCentral as
/// well: the front is then stated for the tables that agree with these
/// flights (Theorem 8.13).
[[nodiscard]] Certificate makeBracketCertificate(const Instance& instance, const BracketResult& result);

/// Why makeBracketCertificate cannot state a bracket whose gaps and fastest
/// point are all closed, or nothing if it can. `zeno` calls a front exact
/// only when a certificate can state it. One case is left: the fastest point
/// is certified by the work bound of the instance's own central table, which
/// violates the hub triangles (T), so that no checker could recompute the
/// bound. The result need not hold plans. Nothing for a result that is not
/// BracketResult::exact() (the question does not arise).
[[nodiscard]] std::optional<std::string> noCertificateReason(const Instance& instance, const BracketResult& result);

void writeCertificate(std::ostream& out, const Certificate& certificate);
/// Throws std::runtime_error with the line number on a syntax error.
[[nodiscard]] Certificate readCertificate(std::istream& in);

struct CertificateCheck
{
    bool ok = false;
    std::vector<std::string> errors;  ///< every failed obligation
    std::vector<std::string> relied; ///< assumptions the accepted obligations needed
    bool reliedWork = false;         ///< `fastest work` relied on T or T+AL
    bool reliedPrice = false;        ///< a `price` bound relied on T or T+AL
    std::size_t split = 0;           ///< bounds of the kind `split` of an accepted certificate
    std::size_t splitCases = 0;      ///< their leaves, in all
    std::size_t priceCentral = 0;    ///< bounds of the kind `price-central` of an accepted certificate, verified on the listed central flights
    bool reliedOdd = false;          ///< an `odd` bound relied on H (one plane, tested)
    std::size_t centralFlights = 0;  ///< listed central flights of an accepted certificate: the front is for the tables that agree with them
};

/// Reference checker: verifies the four obligations of the format, and rejects
/// an assumption other than "S", "A1", "A1|AD", "A1-NS", "T+AL", "T" and "H", "S"
/// listed for non-symmetric durations, and "T+AL" listed for durations that are
/// not aligned. The bounds `roles`, `lagrangian`, `balanced` and `search` need
/// "A1-NS" or "T+AL"; the report relies on "A1-NS" when it is listed, and on
/// "T+AL" otherwise. `fastest work` needs "T" or "T+AL", and the fastest
/// makespan must be the work bound recomputed from the durations; the report
/// relies on "T" when it is listed, and on "T+AL" otherwise. The kind `price`
/// (gaps and fastest point) needs "T" or "T+AL" and the level M_{i+1} - 1 (M_1 - 1
/// for the fastest point); the bound is evaluatePrice's, at least C_i for a gap,
/// and an infeasibility proof for the fastest point. The kind `price-central`
/// is the same, evaluated on the listed central flights; it needs a `central`
/// block. The kind `odd` (gaps and
/// fastest point) needs "H" and one plane, which is tested: the bound at the
/// level M_{i+1} - 1 is the cheapest multiset of 2t - 1 landings of crossing
/// weight d + dbar at most that level (Corollary 5.18). It uses the
/// library's dynamic programs for the gap bounds, so it is a consistency check
/// of the solver, not an independent proof; the Lean checker is.
[[nodiscard]] CertificateCheck checkCertificate(const Certificate& certificate);

/// Trees of case splits from a file (zeno --splits): one per line, as
/// `<level> <tree>`, the tree written as in a `split` gap of a certificate
/// (doc/certificate-format.md), for an instance with n cities. Comments and
/// blank lines as in a certificate. Throws std::runtime_error on a malformed
/// line.
[[nodiscard]] std::vector<SplitProof> readSplitProofs(std::istream& input, int n);
} // namespace zeno
