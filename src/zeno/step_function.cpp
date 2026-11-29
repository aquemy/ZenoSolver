#include <zeno/step_function.hpp>

#include <zeno/parallel.hpp>

#include <algorithm>
#include <atomic>
#include <cstdint>
#include <limits>
#include <map>

namespace zeno
{
namespace
{
std::size_t at(int v) { return static_cast<std::size_t>(v); }

constexpr Time kNever = std::numeric_limits<Time>::max();

/// out = op(a(T - ashift), b(T - bshift)) for from <= T <= limit, by one merge
/// of the steps (the steps before `from` only set the values at `from`).
template<class Op>
void combine(const StepFunction& a, Time ashift, const StepFunction& b, Time bshift, Time from, Time limit, Op op, StepFunction& out)
{
    out.clear();
    const auto& ax = a.steps();
    const auto& av = a.values();
    const auto& bx = b.steps();
    const auto& bv = b.values();
    std::size_t i = 0, j = 0;
    Cost va = kInfCost, vb = kInfCost;
    bool started = false;
    while(true)
    {
        const Time ta = i < ax.size() ? ax[i] + ashift : kNever;
        const Time tb = j < bx.size() ? bx[j] + bshift : kNever;
        const Time t = std::min(ta, tb);
        if(t == kNever || t > limit)
            break;
        if(!started && t > from)
        {
            out.push(from, op(va, vb));
            started = true;
        }
        if(ta == t)
            va = av[i++];
        if(tb == t)
            vb = bv[j++];
        if(t >= from)
        {
            out.push(t, op(va, vb));
            started = true;
        }
    }
    if(!started && from <= limit)
        out.push(from, op(va, vb));
}

/// G[m][.] for every m in [1, G.maxLandings()], as step functions of the budget.
std::vector<StepFunction> oneTreeFunctions(const OnePlaneTable& G, Time hi)
{
    std::vector<StepFunction> g(at(G.maxLandings() + 1));
    for(int m = 1; m <= G.maxLandings(); ++m)
        g[at(m)] = StepFunction::staircase(G.paretoPoints(m, hi));
    return g;
}

/// The first level where f(T - shift) is finite, kNever when none.
Time firstFinite(const StepFunction& f, Time shift)
{
    for(std::size_t k = 0; k < f.size(); ++k)
        if(!isInf(f.values()[k]))
            return f.steps()[k] + shift;
    return kNever;
}
} // namespace

Cost StepFunction::operator()(Time T) const noexcept
{
    const auto it = std::upper_bound(x_.begin(), x_.end(), T);
    return it == x_.begin() ? kInfCost : v_[static_cast<std::size_t>(it - x_.begin()) - 1];
}

StepFunction StepFunction::constant(Cost c)
{
    StepFunction f;
    f.push(0, c);
    return f;
}

StepFunction StepFunction::staircase(const std::vector<std::pair<Time, Cost>>& points)
{
    StepFunction f;
    for(const auto& [load, cost] : points)
        f.push(load, cost);
    return f;
}

void StepFunction::push(Time at, Cost value)
{
    if(isInf(value))
        value = kInfCost;
    if(v_.empty() ? isInf(value) : value == v_.back())
        return;
    if(!x_.empty() && x_.back() == at)
    {
        // A later value at the same step replaces the earlier one.
        v_.back() = value;
        if(v_.size() >= 2 && v_[v_.size() - 2] == value)
        {
            x_.pop_back();
            v_.pop_back();
        }
        else if(v_.size() == 1 && isInf(value))
        {
            x_.clear();
            v_.clear();
        }
        return;
    }
    x_.push_back(at);
    v_.push_back(value);
}

void StepFunction::clear() noexcept
{
    x_.clear();
    v_.clear();
}

void accumulateMin(StepFunction& out, const StepFunction& a, const StepFunction& b, Time shift, Cost add, Time from, Time limit,
                   StepFunction& scratch)
{
    combine(a, 0, b, shift, from, limit, [add](Cost u, Cost w) { return addCost(addCost(u, w), add); }, scratch);
    if(scratch.empty())
        return;
    if(out.empty())
    {
        std::swap(out, scratch);
        return;
    }
    thread_local StepFunction merged;
    combine(out, 0, scratch, 0, from, kNever - 1, [](Cost u, Cost w) { return std::min(u, w); }, merged);
    std::swap(out, merged);
}

void maskAbove(StepFunction& f, const StepFunction& bound, Cost offset, Time from, Time limit, StepFunction& scratch)
{
    combine(f, 0, bound, 0, from, limit, [offset](Cost u, Cost w) { return !isInf(u) && !isInf(w) && u + offset > w ? kInfCost : u; }, scratch);
    std::swap(f, scratch);
}

StepFunction relaxedFunction(const ReducedInstance& r, const OnePlaneTable& G, Time lo, Time hi, unsigned threads, LevelStats* stats,
                             const StepFunction* bound)
{
    const int s = r.landings(), groupMax = std::min(r.maxGroup(), G.maxLandings());
    auto g = oneTreeFunctions(G, hi);
    const Cost cmin = *std::ranges::min_element(r.c);
    if(bound)
    {
        // A group of m landings leaves s - m landings at c_min or more.
        StepFunction scratch;
        for(int m = 1; m < static_cast<int>(g.size()); ++m)
            maskAbove(g[at(m)], *bound, static_cast<Cost>(s - m) * cmin, lo, hi, scratch);
    }
    std::vector<StepFunction> prev(at(s + 1)), cur(at(s + 1));
    prev[0] = StepFunction::constant(0);
    std::atomic<std::uint64_t> work{0};
    for(int planes = 1; planes <= r.p; ++planes)
    {
        // Every cell J of the row is independent of the others.
        parallelFor(at(s + 1), threads, [&](std::size_t J) {
            StepFunction& out = cur[J];
            out.clear();
            thread_local StepFunction scratch;
            std::uint64_t mine = 0;
            for(int m = 1; m <= std::min(groupMax, static_cast<int>(J)); ++m)
            {
                const StepFunction& before = prev[J - at(m)];
                if(before.empty() || g[at(m)].empty())
                    continue;
                accumulateMin(out, before, g[at(m)], 0, 0, lo, hi, scratch);
                mine += before.size() + g[at(m)].size();
            }
            if(bound && !out.empty())
                maskAbove(out, *bound, static_cast<Cost>(s - static_cast<int>(J)) * cmin, lo, hi, scratch);
            work += mine;
        });
        std::swap(prev, cur);
    }
    if(stats)
        stats->relaxations += work;
    return prev[at(s)];
}

StepFunction forestFunction(const ReducedInstance& r, const OnePlaneTable& G, Time lo, Time hi, int maxTreePlanes, unsigned threads,
                            LevelStats* stats)
{
    const int n = r.n(), s = r.landings(), Q = std::max(1, std::min(maxTreePlanes, r.p));
    const auto g = oneTreeFunctions(G, hi);
    const int rrMax = G.maxLandings();
    const auto S = at(s + 1);
    // kids[q][j]: per tau, the cheapest children configurations of one plane
    // with q planes and j landings in all (as in ForestProgram).
    using Kids = std::vector<std::pair<Time, StepFunction>>;
    std::vector<std::vector<Kids>> kids(at(Q), std::vector<Kids>(S));
    std::vector<StepFunction> sub(at(n) * at(Q) * S), root(at(Q + 1) * S);
    const auto subAt = [&](int a, int q, int j) -> StepFunction& { return sub[(at(a) * at(Q) + at(q - 1)) * S + at(j)]; };
    const auto rootAt = [&](int q, int j) -> StepFunction& { return root[at(q) * S + at(j)]; };
    kids[0][0].emplace_back(0, StepFunction::constant(0));
    std::atomic<std::uint64_t> work{0}, states{0};

    for(int q = 1; q <= Q; ++q)
    {
        const bool childAllowed = q <= Q - 1;
        // root(q, j) and sub(a, q, j), cell by cell: a plane with children
        // kids(q - 1, jk) and an odd filler of rr landings, jk + rr = j (root)
        // or jk + rr + 1 = j (child, with its own landing in its label a).
        const std::size_t cells = at(1 + (childAllowed ? n : 0)) * S;
        parallelFor(cells, threads, [&](std::size_t cell) {
            const int j = static_cast<int>(cell % S);
            const int label = static_cast<int>(cell / S) - 1; // -1: the root cell
            thread_local StepFunction scratch;
            std::uint64_t mine = 0;
            StepFunction& out = label < 0 ? rootAt(q, j) : subAt(label, q, j);
            const Time pick = label < 0 ? 0 : r.pick[at(label)];
            const Cost labelCost = label < 0 ? 0 : r.c[at(label)];
            const int own = label < 0 ? 0 : 1;
            for(int rr = 1; rr + own <= j && rr <= rrMax; rr += 2)
            {
                const int jk = j - own - rr;
                for(const auto& [tau, K] : kids[at(q - 1)][at(jk)])
                {
                    if(firstFinite(g[at(rr)], tau + pick) > hi)
                        break; // by increasing tau
                    accumulateMin(out, K, g[at(rr)], tau + pick, labelCost, lo, hi, scratch);
                    mine += K.size() + g[at(rr)].size();
                }
            }
            work += mine;
        });
        if(!childAllowed)
            break;

        // kids(q, j) = kids(q - qc, j - 1 - jc) plus one child subtree (b, qc, jc),
        // the parent dropping its passenger in b (drop[b] added to tau).
        parallelFor(S, threads, [&](std::size_t jj) {
            const int j = static_cast<int>(jj);
            if(j == 0)
                return;
            thread_local StepFunction scratch;
            std::uint64_t mine = 0;
            std::map<Time, StepFunction> byTau;
            for(int b : r.byDrop)
            {
                const Time db = r.drop[at(b)];
                if(db > hi)
                    break;
                for(int qc = 1; qc <= q; ++qc)
                    for(int jc = 2; jc + 1 <= j; ++jc)
                    {
                        const StepFunction& child = subAt(b, qc, jc);
                        if(child.empty())
                            continue;
                        for(const auto& [tauBefore, before] : kids[at(q - qc)][at(j - 1 - jc)])
                        {
                            if(tauBefore + db > hi)
                                break; // by increasing tau
                            accumulateMin(byTau[tauBefore + db], before, child, 0, r.c[at(b)], lo, hi, scratch);
                            mine += before.size() + child.size();
                        }
                    }
            }
            auto& out = kids[at(q)][at(j)];
            for(auto& [tau, f] : byTau)
                if(!f.empty())
                    out.emplace_back(tau, std::move(f));
            work += mine;
            states += out.size();
        });
    }

    // forest(P, J) = min over trees (q, j) of forest(P - q, J - j) + root(q, j),
    // row by row, every cell J of a row independent of the others.
    std::vector<StepFunction> forest(at(r.p + 1) * S);
    forest[0] = StepFunction::constant(0);
    for(int planes = 1; planes <= r.p; ++planes)
        parallelFor(S, threads, [&](std::size_t J) {
            thread_local StepFunction scratch;
            std::uint64_t mine = 0;
            StepFunction& out = forest[at(planes) * S + J];
            for(int q = 1; q <= std::min(Q, planes); ++q)
                for(int j = 1; j <= static_cast<int>(J); ++j)
                {
                    const StepFunction& tree = rootAt(q, j);
                    const StepFunction& before = forest[at(planes - q) * S + J - at(j)];
                    if(tree.empty() || before.empty())
                        continue;
                    accumulateMin(out, before, tree, 0, 0, lo, hi, scratch);
                    mine += before.size() + tree.size();
                }
            work += mine;
        });
    if(stats)
    {
        stats->relaxations += work;
        stats->states += states;
    }
    return forest[at(r.p) * S + at(s)];
}
} // namespace zeno
