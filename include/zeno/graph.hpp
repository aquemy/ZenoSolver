#pragma once

#include <zeno/flights.hpp>
#include <zeno/instance.hpp>
#include <zeno/plan.hpp>

#include <iosfwd>
#include <optional>
#include <string>
#include <vector>

namespace zeno
{
// ---------------------------------------------------------------------------
// Instances on a flight graph (doc/graph-format.md) and their certificates,
// format v3 (doc/certificate-format.md; in Lean, GraphCert and Theorem 8.17,
// GraphCert.check_sound).
//
// A graph instance lists its flights: a flight a -> b of a duration, for some
// ordered pairs of locations (0 = C_I, 1..n the cities, n + 1 = C_G), each pair
// at most once. Nothing else is assumed: a flight may be one-way, join the two
// hubs, or join a location to itself, and a duration may be 0. A plane or a
// passenger flies only the listed flights.
// ---------------------------------------------------------------------------

/// A directed flight of a graph instance: locations as in a Leg.
struct GraphFlight
{
    int from = 0;
    int to = 0;
    Time duration = 0;
    auto operator<=>(const GraphFlight&) const = default;
};

/// An instance on a flight graph: n cities with their landing costs, t
/// passengers and p planes, and the flights, in the order of the file.
struct GraphInstance
{
    int n = 0;
    int t = 0;
    int p = 0;
    std::vector<Cost> c;
    std::vector<GraphFlight> flights;

    /// Why the instance is not one the model accepts (p >= 1, c of length n,
    /// costs and durations non-negative, locations in 0..n+1, no ordered pair
    /// listed twice), or nothing.
    [[nodiscard]] std::optional<std::string> invalid() const;
};

/// Reads the format `zeno-graph 1` (doc/graph-format.md). Throws
/// std::runtime_error with the line number on a syntax error or an instance
/// that invalid() rejects.
[[nodiscard]] GraphInstance readGraphInstance(std::istream& in);
void writeGraphInstance(std::ostream& out, const GraphInstance& instance);

/// A certificate of format v3: the graph instance, the front by increasing
/// makespan with one plan per point, and the trees of the bounds: `fastest`
/// (no landing cost, at the level M_1 - 1), one per gap (at the level
/// M_{i+1} - 1) and `floor` (without time).
struct GraphCertificate
{
    GraphInstance instance;
    Front front;
    std::vector<Plan> plans;
    SplitTree fastest;
    std::vector<SplitTree> gaps;
    SplitTree floor;
};

void writeGraphCertificate(std::ostream& out, const GraphCertificate& certificate);
/// Reads the format `zeno-certificate 3`, as the Lean reader does
/// (parseAnyCert): the header, the points, the plans, the trees; the tests of
/// the header (p >= 1, locations, pairs) are the checker's. Throws
/// std::runtime_error with the line number on a syntax error.
[[nodiscard]] GraphCertificate readGraphCertificate(std::istream& in);

/// The version of a certificate: the second token of its first line that is
/// not blank nor a comment, if that line is `zeno-certificate <version>`.
[[nodiscard]] std::optional<std::string> certificateVersion(const std::string& text);

/// The simulation of a plan on a flight graph, as the Lean checker's
/// planOKDur: every leg is a listed flight, arriving its duration after its
/// departure; every plane flies a route from C_I at time 0 to C_G (each leg
/// leaves where the previous one arrived, no earlier); every passenger is
/// followed greedily from C_I at time 0 (the earliest of its remaining legs
/// out of where it is, by departure then arrival, the first one on a tie)
/// through all its legs to C_G. Cost: the landing costs of the legs that land
/// in a city; makespan: the latest arrival.
[[nodiscard]] PlanCheck checkGraphPlan(const GraphInstance& instance, const Plan& plan);

/// The bound of a tree of case splits on a graph instance, as the Lean
/// checker's gTreeBound (gTreeBoundF in the box of all plans on the flights): at the level `level` (the plans of makespan at most
/// it), or without time (std::nullopt: every plan); with the landing costs of
/// the instance, or none (`costs` false). A leaf whose denominator is 0, whose
/// route or walk inequalities fail, or with a positive charge on a city
/// without an upper end in its case, has bound 0; a leaf whose walks cannot
/// reach C_G has bound kInfCost. Computed in 128-bit arithmetic; a bound
/// above kInfCost is kInfCost, which every cost of a plan is below.
/// The range of the numbers of landings in a city of a case: lo <= landings,
/// and landings <= hi when hi >= 0 (hi < 0: no upper end).
struct LandingRange
{
    std::int64_t lo = 0;
    std::int64_t hi = -1;
    auto operator<=>(const LandingRange&) const = default;
};

struct GraphTreeBound
{
    Cost bound = 0;
    int leaves = 0;
    int failed = 0;        ///< leaves of bound 0 by a failed test
    std::string firstFailure; ///< why the first of them failed
};
/// Splits on the flights (`fleaf`, `fbranch`; gTreeBoundF, Theorem 8.20) are
/// evaluated with a second box, on the numbers of flights from a location to
/// another. With `box` (one range per city) and `flightBox` (one range per
/// ordered pair of locations, by from * (n + 2) + to), the tree is evaluated
/// from those boxes instead of the boxes of all plans (the solver's search of
/// trees evaluates a subtree in the boxes of its node).
[[nodiscard]] GraphTreeBound graphTreeBound(const GraphInstance& instance, std::optional<Time> level, const SplitTree& tree, bool costs,
                                            const std::vector<LandingRange>* box = nullptr, const std::vector<LandingRange>* flightBox = nullptr);

struct GraphCertificateCheck
{
    bool ok = false;
    std::vector<std::string> errors; ///< every failed obligation
    std::size_t cases = 0;           ///< leaves of all the trees
};

/// The reference checker of format v3, the same computation as the Lean
/// checker GraphCert.check: the header (p >= 1, flights between locations
/// 0..n+1, no ordered pair twice, one plan per point), points strictly
/// increasing in makespan and decreasing in cost, every plan simulated on the
/// graph (checkGraphPlan) with the cost and makespan of its point, the tree
/// `fastest` with no landing cost at the level M_1 - 1 of bound at least 1 (or
/// M_1 = 0), one tree per gap at the level M_{i+1} - 1 of bound at least C_i,
/// and the tree `floor` without time of bound at least C_r.
[[nodiscard]] GraphCertificateCheck checkGraphCertificate(const GraphCertificate& certificate);
} // namespace zeno
