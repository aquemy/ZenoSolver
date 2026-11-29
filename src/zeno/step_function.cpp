#include <zeno/step_function.hpp>

#include <algorithm>
#include <limits>
#include <map>

namespace zeno
{
namespace
{
std::size_t at(int v) { return static_cast<std::size_t>(v); }

constexpr Time kNever = std::numeric_limits<Time>::max();

/// out = op(a(T - ashift), b(T - bshift)) for T <= limit, by one merge of the steps.
template<class Op>
void combine(const StepFunction& a, Time ashift, const StepFunction& b, Time bshift, Time limit, Op op, StepFunction& out)
{
    out.clear();
    const auto& ax = a.steps();
    const auto& av = a.values();
    const auto& bx = b.steps();
    const auto& bv = b.values();
    std::size_t i = 0, j = 0;
    Cost va = kInfCost, vb = kInfCost;
    while(true)
    {
        const Time ta = i < ax.size() ? ax[i] + ashift : kNever;
        const Time tb = j < bx.size() ? bx[j] + bshift : kNever;
        const Time t = std::min(ta, tb);
        if(t == kNever || t > limit)
            break;
        if(ta == t)
            va = av[i++];
        if(tb == t)
            vb = bv[j++];
        out.push(t, op(va, vb));
    }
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

void accumulateMin(StepFunction& out, const StepFunction& a, const StepFunction& b, Time shift, Cost add, Time limit,
                   StepFunction& scratch)
{
    combine(a, 0, b, shift, limit, [add](Cost u, Cost w) { return addCost(addCost(u, w), add); }, scratch);
    if(scratch.empty())
        return;
    if(out.empty())
    {
        std::swap(out, scratch);
        return;
    }
    thread_local StepFunction merged;
    combine(out, 0, scratch, 0, kNever - 1, [](Cost u, Cost w) { return std::min(u, w); }, merged);
    std::swap(out, merged);
}

StepFunction relaxedFunction(const ReducedInstance& r, const OnePlaneTable& G, Time hi, LevelStats* stats)
{
    const int s = r.landings(), groupMax = std::min(r.maxGroup(), G.maxLandings());
    const auto g = oneTreeFunctions(G, hi);
    std::vector<StepFunction> prev(at(s + 1)), cur(at(s + 1));
    prev[0] = StepFunction::constant(0);
    StepFunction scratch;
    for(int planes = 1; planes <= r.p; ++planes)
    {
        for(auto& f : cur)
            f.clear();
        for(int J = 1; J <= s; ++J)
            for(int m = 1; m <= std::min(groupMax, J); ++m)
            {
                if(prev[at(J - m)].empty() || g[at(m)].empty())
                    continue;
                accumulateMin(cur[at(J)], prev[at(J - m)], g[at(m)], 0, 0, hi, scratch);
                if(stats)
                    stats->relaxations += prev[at(J - m)].size() + g[at(m)].size();
            }
        std::swap(prev, cur);
    }
    return prev[at(s)];
}

StepFunction forestFunction(const ReducedInstance& r, const OnePlaneTable& G, Time hi, int maxTreePlanes, LevelStats* stats)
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
    StepFunction scratch;
    const auto count = [&](const StepFunction& a, const StepFunction& b) {
        if(stats)
            stats->relaxations += a.size() + b.size();
    };

    for(int q = 1; q <= Q; ++q)
    {
        const bool childAllowed = q <= Q - 1;
        for(int jk = 0; jk < s; ++jk)
            for(const auto& [tau, K] : kids[at(q - 1)][at(jk)])
                for(int rr = 1; jk + rr <= s && rr <= rrMax; rr += 2)
                {
                    const StepFunction& filler = g[at(rr)];
                    if(firstFinite(filler, tau) > hi)
                        break; // more landings need at least as much load
                    accumulateMin(rootAt(q, jk + rr), K, filler, tau, 0, hi, scratch);
                    count(K, filler);
                    if(!childAllowed || jk + rr + 1 > s)
                        continue;
                    for(int a : r.byPick)
                    {
                        if(firstFinite(filler, tau + r.pick[at(a)]) > hi)
                            break; // by increasing pick weight
                        accumulateMin(subAt(a, q, jk + rr + 1), K, filler, tau + r.pick[at(a)], r.c[at(a)], hi, scratch);
                        count(K, filler);
                    }
                }
        if(!childAllowed)
            break;

        // kids(q, j) = kids(q - qc, j - 1 - jc) plus one child subtree (b, qc, jc),
        // the parent dropping its passenger in b (drop[b] added to tau).
        for(int j = 1; j <= s; ++j)
        {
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
                            accumulateMin(byTau[tauBefore + db], before, child, 0, r.c[at(b)], hi, scratch);
                            count(before, child);
                        }
                    }
            }
            auto& out = kids[at(q)][at(j)];
            for(auto& [tau, f] : byTau)
                if(!f.empty())
                    out.emplace_back(tau, std::move(f));
            if(stats)
                stats->states += out.size();
        }
    }

    // forest(P, J) = min over trees (q, j) of forest(P - q, J - j) + root(q, j).
    std::vector<StepFunction> forest(at(r.p + 1) * S);
    forest[0] = StepFunction::constant(0);
    for(int planes = 1; planes <= r.p; ++planes)
        for(int q = 1; q <= std::min(Q, planes); ++q)
            for(int j = 1; j <= s; ++j)
            {
                const StepFunction& tree = rootAt(q, j);
                if(tree.empty())
                    continue;
                for(int J = j; J <= s; ++J)
                {
                    const StepFunction& before = forest[at(planes - q) * S + at(J - j)];
                    if(before.empty())
                        continue;
                    accumulateMin(forest[at(planes) * S + at(J)], before, tree, 0, 0, hi, scratch);
                    count(before, tree);
                }
            }
    return forest[at(r.p) * S + at(s)];
}
} // namespace zeno
