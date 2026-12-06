#pragma once

#include <zeno/graph.hpp>

#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace zeno
{
// ---------------------------------------------------------------------------
// Solving an instance on a flight graph (zeno graph FILE): a front with a plan
// per point, and the trees of case splits that certify it, written as a
// certificate of format v3 (zeno/graph.hpp).
//
// The plans come from untrusted searches and are kept only when the simulation
// on the graph (checkGraphPlan) confirms their point:
//  - the thread configurations on the graph (Definition 4.1 of
//    doc/theory/general-graphs.md): return routes from C_G to C_I flown empty,
//    their flights dealt into the blocks of the planes, and between them ways,
//    each a Pareto-optimal path (duration, landing cost) of the graph. Under
//    (P), flights of duration at least 1, every plan is weakly dominated by
//    one (Theorem 4.2(b) there; Corollary 5.37 of the note in Lean): with
//    every Pareto-optimal way and no work limit the search would find the
//    front; with a work limit it finds what it finds.
//  - the metric closure, when the graph is undirected, connected and has no
//    flight between the hubs: the clique instance of its shortest durations,
//    solved by the clique solver, its plans unfolded along shortest paths.
// The bounds are trees of case splits (the kind `split`), searched here: the
// linear program of the prices (Proposition 8.16) at the root, and, where its
// rounded prices do not reach the cost to prove, a branch on the number of
// landings of a city whose landings are fractional in the program's optimal
// fractional plan, recursively within limits. Every tree is evaluated by
// graphTreeBound, the checker's computation, before it is kept. A front is
// exact only when its certificate, checked by checkGraphCertificate, is
// accepted.
// ---------------------------------------------------------------------------

struct GraphSolveOptions
{
    /// Work limit of the search of the thread configurations: timetables
    /// solved and blocks dealt. Deterministic: no clock.
    std::uint64_t threadWork = 20'000'000;
    /// At most this many Pareto-optimal ways between two locations, the
    /// fastest first, and this many return routes, the shortest first.
    int waysPerPair = 6;
    int routes = 64;
    /// Search the thread configurations / use the metric closure.
    bool threads = true;
    bool closure = true;
    /// Seconds of the clique solver's refinement of open gaps, for the closure.
    double closureSeconds = 5;
    /// Work limit of one linear program of the prices (units of
    /// PriceProgram::work), and the largest time-expanded program: a level
    /// with (level + 1) * flights above this is not tried.
    std::uint64_t programWork = 500'000'000;
    std::uint64_t programSize = 4'000'000;
    /// The search of a tree: at most this many programs and this depth.
    int splitNodes = 64;
    int splitDepth = 12;
};

/// How one bound of the front was settled.
struct GraphBound
{
    std::optional<SplitTree> tree; ///< a tree whose bound reaches what is needed, if found
    /// The best bound verified (graphTreeBound) at this place: a lower bound on
    /// the cost of the plans below the point (gaps, floor), or 1 if the
    /// fastest point is proved (0 otherwise). kInfCost: no plan at all.
    Cost verified = 0;
    /// The optimum of the linear program at the root, when it ran: a
    /// direction (floating point), not a bound that anything states.
    std::optional<double> optimum;
    int programs = 0; ///< linear programs solved
    std::string why;  ///< why no tree was found, when none was
};

struct GraphSolveResult
{
    Front front;             ///< by increasing makespan
    std::vector<Plan> plans; ///< plans[i] realises front[i], checked by checkGraphPlan
    std::vector<char> fromClosure; ///< per point: its plan comes from the metric closure
    GraphBound fastest;
    std::vector<GraphBound> gaps;
    GraphBound floor;
    /// The certificate of the front was written and accepted by
    /// checkGraphCertificate: the front is exact (Theorem 8.17).
    bool exact = false;
    std::optional<GraphCertificate> certificate; ///< when exact
    // Statistics.
    bool threadSearched = false;
    bool threadComplete = false;      ///< every configuration within the ways and routes kept was tried
    std::uint64_t threadWork = 0;
    std::uint64_t configurations = 0; ///< timetables solved
    std::uint64_t rejected = 0;       ///< plans the simulation did not confirm (expected 0)
    bool closureUsed = false;
    std::string closureWhy;           ///< why the closure was not used, when not
    double seconds = 0;
};

/// Solves a valid graph instance (GraphInstance::invalid() empty). An empty
/// front means that no plan was found: no route from C_I to C_G, or, with
/// t > p, none back.
[[nodiscard]] GraphSolveResult solveGraph(const GraphInstance& instance, const GraphSolveOptions& options = {});
} // namespace zeno
