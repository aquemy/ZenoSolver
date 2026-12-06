#pragma once

#include <string>
#include <string_view>
#include <vector>

namespace zeno
{
/// Run-time switches of the algorithmic optimisations, for ablation
/// benchmarks (bench/tools/ablation.py): the same binary times each
/// optimisation alone, against all of them off. Every optimisation is exact:
/// a switch changes the work done, never the front, nor the soundness of a
/// bracket. All switches default to on, except thread-pool. Two switches are
/// not optimisations: run-configs and thread-configs add achieved points
/// (simulated plans) to a bracket that is not exact; they leave an exact front
/// as it is, and the soundness of a bracket too.
struct Switches
{
    /// forest-prune: the level programs drop partial structures whose cost
    /// plus (s - j) c_min exceeds an upper bound already known at that level
    /// (ForestTuning::bound).
    bool forestPrune = true;
    /// forest-merge: the link-forest DP merges its children staircases by a
    /// tournament of pairwise merges instead of sorting the candidates
    /// (ForestTuning::merge).
    bool forestMerge = true;
    /// thread-pool: parallelFor runs on a persistent pool of workers instead
    /// of creating threads at every call (zeno/parallel.hpp). Process-wide:
    /// solveFront and solveBracket apply it when they start. Off by default:
    /// in the ablation over the sweep-sym suites (on a loaded machine) it
    /// made the wall time worse (0.76x, geometric mean) at the same CPU time.
    bool threadPool = false;
    /// step-functions: the symmetric solver computes the bounds L and U (pairs)
    /// at every level at once, as step functions of T (zeno/step_function.hpp),
    /// and runs per-level programs only where they differ.
    bool stepFunctions = true;
    /// role-dp: the balanced role program (BalancedRoles) of the non-symmetric
    /// bracket takes its fast path: a flat state index, options by cost with a
    /// stop at the target, sparse norms, the last plane by lookup, a balance
    /// bound (the imbalance left costs its landings), and from four planes on
    /// the layers up to ceil(p / 2) planes only, joined to themselves.
    bool roleDp = true;
    /// schedule-search: the exact schedule search of a role configuration
    /// (exactSchedule) builds only valid matchings, with symmetry and
    /// availability cuts.
    bool scheduleSearch = true;
    /// gap-search: the exact search of a gap (searchGap) uses sparse norms, the
    /// last plane by lookup, and a balance bound.
    bool gapSearch = true;
    /// table-merge: the one-plane table's staircase layout merges the shifted
    /// staircases of the row before instead of sorting the candidates.
    bool tableMerge = true;
    /// balanced-first: at each open gap's level, the refinement of the
    /// non-symmetric bracket runs the balanced role program first, and the
    /// Lagrangian bound only where the program gives up (its state or work
    /// limit, or the time limit). Off, the Lagrangian bound first and the
    /// program where it falls short of the gap's cost, as before the switch.
    /// Both are lower bounds of the same balanced optimum, and a complete
    /// program reaches the gap's cost whenever the Lagrangian bound does, so
    /// the gaps certified are the same, except where the time limit cuts the
    /// refinement; only the kind of some proofs changes (balanced instead of
    /// lagrangian). On the 204 instances of the suite it divides the time by
    /// 6; where the program gives up at its limits and the Lagrangian bound
    /// closes the gap, it costs the program's time (tests/price-central/
    /// open-gaps.dat: 2.4 s off, 4.9 s on).
    bool balancedFirst = true;
    /// price-bound: on a non-symmetric instance whose central flights satisfy
    /// the hub triangles (T), the bracket searches prices (Proposition 3.8,
    /// searchPrices in zeno/flights.hpp) for the gaps its other bounds leave
    /// unproved and for an uncertified fastest point. It never changes the
    /// points of the bracket, only which gaps are certified.
    bool priceBound = true;
    /// price-program: the price search solves the linear program of the prices
    /// first (solvePriceProgram in zeno/flights.hpp) and runs the supergradient
    /// ascent only where the program stops without a verdict. Off, the search
    /// is the ascent alone, as before the program. Like price-bound it never
    /// changes the points of the bracket, only which gaps are certified, and
    /// every price it returns went through evaluatePrice. No effect when
    /// price-bound is off.
    bool priceProgram = true;
    /// price-central: after the price search on the least table that (T)
    /// allows, the bracket solves the linear program of the prices on the
    /// instance's own central table for the gaps and the fastest point that
    /// are still uncertified, and keeps the central flights that those bounds
    /// rely on (BracketResult::priceCentral), which a certificate then lists
    /// (the kind `price-central`, Theorem 8.13). Like price-bound it never
    /// changes the points of the bracket, only which gaps are certified, and
    /// every price it returns went through evaluatePrice on the listed
    /// flights. A front it certifies is exact for the central tables that
    /// agree with the listed flights. No effect when price-bound or
    /// price-program is off.
    bool priceCentral = true;
    /// one-plane: with one plane and central flights that satisfy the hub
    /// triangles through C_I (H), solveBracket returns the exact front of
    /// Corollary 5.18 (solveOnePlane) instead of bracketing. The points are
    /// the same: the bracket's upper points of one plane are the odd
    /// multisets. Off, the gaps are certified only by the bracket's own bounds.
    bool onePlane = true;
    /// run-configs: on a non-symmetric instance with t = p + 1, two planes or
    /// more and a central table that violates (A1-NS), solveBracket also
    /// builds the run configurations (zeno/run_configs.hpp), plans that may
    /// fly between central cities, and keeps those that no achieved point
    /// weakly dominates. Each is checked by simulation. Unlike the other
    /// switches it changes the points of a bracket: it adds achieved points.
    /// It adds no bound, so it certifies nothing by itself, and a front that
    /// is exact without it is the same with it.
    bool runConfigs = true;
    /// thread-configs: on a non-symmetric instance with t >= p + 2 and a
    /// central table that violates (A1-NS), solveBracket also searches thread
    /// configurations (zeno/thread_configs.hpp), plans that may fly between
    /// central cities, below a fastest point and inside the gaps that its
    /// bounds leave uncertified, and keeps those it finds there. Each is
    /// checked by simulation. Like run-configs it changes the points of a
    /// bracket: it adds achieved points. It adds no bound, so it certifies
    /// nothing by itself, and a front that is exact without it is the same
    /// with it.
    bool threadConfigs = true;
};

/// The switch names, as `applySwitches` and `zeno --switches` take them.
[[nodiscard]] std::vector<std::string_view> switchNames();

/// Applies a comma-separated list of `name=on` or `name=off` to `switches`,
/// left to right; the name `all` sets every switch. Throws
/// std::invalid_argument on an unknown name or value.
void applySwitches(Switches& switches, std::string_view list);

/// The switches as `name=on,name=off,...`, in the order of switchNames().
[[nodiscard]] std::string describeSwitches(const Switches& switches);
} // namespace zeno
