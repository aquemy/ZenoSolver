#pragma once

#include <zeno/forest.hpp>
#include <zeno/one_plane.hpp>
#include <zeno/reduce.hpp>
#include <zeno/types.hpp>

#include <utility>
#include <vector>

namespace zeno
{
/// A step function of the level T >= 0: the value v[k] on [x[k], x[k + 1]),
/// v[last] from x[last] on, and +infinity before x[0] (everywhere when
/// empty). Steps are strictly increasing and consecutive values differ.
/// Values need not be monotone.
class StepFunction
{
public:
    [[nodiscard]] Cost operator()(Time T) const noexcept;
    [[nodiscard]] std::size_t size() const noexcept { return x_.size(); }
    [[nodiscard]] bool empty() const noexcept { return x_.empty(); }
    [[nodiscard]] const std::vector<Time>& steps() const noexcept { return x_; }
    [[nodiscard]] const std::vector<Cost>& values() const noexcept { return v_; }

    /// The constant c on [0, infinity).
    [[nodiscard]] static StepFunction constant(Cost c);
    /// T -> the cost of the last point with load <= T, for points (load, cost)
    /// by increasing load (a OnePlaneTable staircase, G[m][.]).
    [[nodiscard]] static StepFunction staircase(const std::vector<std::pair<Time, Cost>>& points);

    /// Appends a step at `at` (beyond the last one); an unchanged value, or a
    /// leading +infinity, adds nothing.
    void push(Time at, Cost value);
    void clear() noexcept;

private:
    std::vector<Time> x_;
    std::vector<Cost> v_;
};

/// out = min(out, a(T) + b(T - shift) + add) for from <= T <= limit
/// (saturating sums); out, a and the result are only meaningful from `from`
/// on. `scratch` is a buffer the caller keeps to avoid allocations.
void accumulateMin(StepFunction& out, const StepFunction& a, const StepFunction& b, Time shift, Cost add, Time from, Time limit,
                   StepFunction& scratch);

/// relaxedCost (lemma R) at every level lo <= T <= hi, in one pass: the same
/// recurrence with pointwise sums and minimums of step functions. G must
/// cover hi and maxGroup() landings. The function is meaningful on [lo, hi]
/// only. Its cells run on up to `threads` threads (0: all cores).
///
/// With `bound`, an upper bound on L at every level (U), the cells drop the
/// values whose cost plus (s - J) c_min exceeds the bound at that level, as
/// ForestTuning::bound does level by level: L stays exact.
[[nodiscard]] StepFunction relaxedFunction(const ReducedInstance& r, const OnePlaneTable& G, Time lo, Time hi, unsigned threads = 1,
                                           LevelStats* stats = nullptr, const StepFunction* bound = nullptr);

/// forestCost with trees of at most maxTreePlanes planes at every level
/// lo <= T <= hi, in one pass. Every plane has the same budget T, so only the
/// one-plane table is shifted (by tau) and every other function is needed on
/// [lo, hi] only. A plane's children are kept per value of tau (their labels'
/// durations) as one step function, the pointwise minimum of the
/// configurations with that tau. Cells run on up to `threads` threads.
[[nodiscard]] StepFunction forestFunction(const ReducedInstance& r, const OnePlaneTable& G, Time lo, Time hi, int maxTreePlanes,
                                          unsigned threads = 1, LevelStats* stats = nullptr);
} // namespace zeno
