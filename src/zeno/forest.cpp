#include <zeno/forest.hpp>

#include <algorithm>
#include <stdexcept>
#include <vector>

namespace zeno
{
namespace
{
void checkLevel(const ReducedInstance& r, const OnePlaneTable& G, Time T)
{
    if(T < 0 || T > G.maxLevel() || G.maxLandings() < r.maxGroup())
        throw std::invalid_argument("forest: the one-plane table does not cover the level");
}

std::size_t at(int v) { return static_cast<std::size_t>(v); }

Cost minCost(const ReducedInstance& r) { return *std::ranges::min_element(r.c); }

/// Pruning of ForestTuning::bound: keep a partial structure of cost `cost`
/// covering j landings iff cost + (s - j) c_min <= bound.
struct Pruning
{
    Cost bound;
    Cost cmin;
    int s;
    [[nodiscard]] bool active() const noexcept { return !isInf(bound); }
    [[nodiscard]] bool drop(Cost cost, int j) const noexcept
    {
        return active() && !isInf(cost) && cost + static_cast<Cost>(s - j) * cmin > bound;
    }
};

/// forest[P][J]: cheapest way to cover P planes and J landings with trees,
/// root(q, j) being the cheapest tree with q planes and j landings.
template<class RootCost>
std::vector<Cost> combineTrees(int p, int s, int maxTree, RootCost root, LevelStats* stats, const Pruning& prune)
{
    const auto width = at(s + 1);
    std::vector<Cost> forest(at(p + 1) * width, kInfCost);
    forest[0] = 0;
    for(int planes = 1; planes <= p; ++planes)
    {
        Cost* after = forest.data() + at(planes) * width;
        for(int q = 1; q <= std::min(maxTree, planes); ++q)
            for(int j = 1; j <= s; ++j)
            {
                const Cost tree = root(q, j);
                if(isInf(tree) || prune.drop(tree, j))
                    continue;
                const Cost* before = forest.data() + at(planes - q) * width;
                for(int J = j; J <= s; ++J)
                    if(!isInf(before[J - j]))
                        after[J] = std::min(after[J], before[J - j] + tree);
                if(stats)
                    stats->relaxations += at(s - j + 1);
            }
        if(prune.active())
            for(int J = 0; J <= s; ++J)
                if(prune.drop(after[J], J))
                    after[J] = kInfCost;
    }
    return forest;
}
} // namespace

std::vector<int> LinkForest::group(std::size_t k) const
{
    std::vector<int> g = planes[k].filler;
    if(planes[k].parent >= 0)
        g.push_back(planes[k].parentCity);
    for(std::size_t child : children(k))
        g.push_back(planes[child].parentCity);
    std::ranges::sort(g);
    return g;
}

std::vector<std::size_t> LinkForest::children(std::size_t k) const
{
    std::vector<std::size_t> out;
    for(std::size_t i = 0; i < planes.size(); ++i)
        if(planes[i].parent == static_cast<int>(k))
            out.push_back(i);
    return out;
}

Cost relaxedCost(const ReducedInstance& r, const OnePlaneTable& G, Time T, LevelStats* stats, const ForestTuning& tuning)
{
    checkLevel(r, G, T);
    // Every group is a one-plane tree with any positive number of landings.
    const auto forest = combineTrees(r.p, r.landings(), 1, [&](int, int m) {
        return m <= r.maxGroup() ? G(m, T) : kInfCost;
    }, stats, Pruning{tuning.bound, minCost(r), r.landings()});
    return forest.back();
}

std::vector<ForestProgram::KidStep>& ForestProgram::kids(int q, int j) noexcept { return kids_[at(q) * S_ + at(j)]; }
const std::vector<ForestProgram::KidStep>& ForestProgram::kids(int q, int j) const noexcept { return kids_[at(q) * S_ + at(j)]; }
Cost& ForestProgram::sub(int a, int q, int j) noexcept { return sub_[(at(a) * at(Q_) + at(q - 1)) * S_ + at(j)]; }
Cost ForestProgram::sub(int a, int q, int j) const noexcept { return sub_[(at(a) * at(Q_) + at(q - 1)) * S_ + at(j)]; }
Cost& ForestProgram::root(int q, int j) noexcept { return root_[at(q) * S_ + at(j)]; }
Cost ForestProgram::root(int q, int j) const noexcept { return root_[at(q) * S_ + at(j)]; }
Cost ForestProgram::forest(int planes, int j) const noexcept { return forest_[at(planes) * S_ + at(j)]; }

ForestProgram::ForestProgram(const ReducedInstance& r, const OnePlaneTable& G, Time T, int maxTreePlanes, LevelStats* stats,
                             const ForestTuning& tuning)
    : r_(r)
    , G_(G)
    , T_(T)
    , Q_(std::max(1, std::min(maxTreePlanes, r.p)))
    , s_(r.landings())
    , S_(at(r.landings() + 1))
{
    checkLevel(r, G, T);
    const int n = r.n(), s = s_, Q = Q_;
    const Pruning prune{tuning.bound, minCost(r), s};
    kids_.assign(at(Q) * S_, {});
    sub_.assign(at(n) * at(Q) * S_, kInfCost);
    root_.assign(at(Q + 1) * S_, kInfCost);
    kids(0, 0).push_back({0, 0, -1, 0, 0, -1});

    // kids(q, j): the children of one plane, q planes and j landings in total
    // (the subtrees plus the plane's own copy of each child edge label), as a
    // staircase over tau = the sum of the child labels' durations (strictly
    // increasing) and cost (strictly decreasing): a larger tau leaves less
    // load for the filler, so only these points matter.
    // sub(a, q, j): a subtree of q planes and j landings hanging from its
    // parent by an edge labelled a (its root's copy of a included).
    // root(q, j): a whole tree.
    struct Run
    {
        const std::vector<KidStep>* before;
        Time dtau;
        Cost dcost;
        int b, qc, jc;
        [[nodiscard]] KidStep first(std::size_t i) const
        {
            const KidStep& k = (*before)[i];
            return {k.tau + dtau, k.cost + dcost, b, qc, jc, static_cast<int>(i)};
        }
    };
    std::vector<KidStep> candidates;
    std::vector<Run> runs;
    std::vector<KidStep> pool, next;
    std::vector<std::pair<std::size_t, std::size_t>> spans, nextSpans;
    for(int q = 1; q <= Q; ++q)
    {
        // A plane with q - 1 descendants: its children plus an odd filler.
        const bool childAllowed = q <= Q - 1;
        for(int jk = 0; jk < s; ++jk)
            for(const KidStep& step : kids(q - 1, jk))
            {
                const Time rootBudget = T - step.tau;
                for(int rr = 1; jk + rr <= s && rr <= G.maxLandings(); rr += 2)
                {
                    const Cost asRoot = G(rr, rootBudget);
                    if(isInf(asRoot))
                        break; // G grows with rr at a fixed budget
                    // G(rr + 2, .) >= G(rr, .) + 2 c_min, so the pruning bound
                    // of a root (and of a filler) grows with rr: stop there.
                    if(prune.drop(step.cost + asRoot, jk + rr))
                        break;
                    root(q, jk + rr) = std::min(root(q, jk + rr), step.cost + asRoot);
                    if(!childAllowed || jk + rr + 1 > s)
                        continue;
                    // A child plane picks its passenger up in its parent
                    // edge's city a: that landing weighs pick[a].
                    for(int a : r.byPick)
                    {
                        const Cost filler = G(rr, rootBudget - r.pick[at(a)]);
                        if(isInf(filler))
                            break; // by increasing pick weight: less budget
                        const Cost value = r.c[at(a)] + step.cost + filler;
                        if(prune.drop(value, jk + rr + 1))
                            continue;
                        Cost& cell = sub(a, q, jk + rr + 1);
                        cell = std::min(cell, value);
                    }
                    if(stats)
                        stats->relaxations += at(n) + 1;
                }
            }
        if(!childAllowed)
            break;

        // kids(q, j) = kids(q - qc, j - 1 - jc) plus one child subtree (b, qc, jc).
        // Each (b, qc, jc) contributes a run: the staircase kids(q - qc, j - 1 - jc)
        // shifted by (drop[b], c_b + child), still sorted by tau with
        // decreasing cost. kids(q, j) is the Pareto staircase of all runs.
        for(int j = 1; j <= s; ++j)
        {
            runs.clear();
            // The parent drops the passenger in the child edge's city b: that
            // landing weighs drop[b] in the parent's load (tau).
            for(int b : r.byDrop)
            {
                const Time db = r.drop[at(b)];
                if(db > T)
                    break;
                const Cost cb = r.c[at(b)];
                for(int qc = 1; qc <= q; ++qc)
                    for(int jc = 2; jc + 1 <= j; ++jc)
                    {
                        const Cost child = sub(b, qc, jc);
                        if(isInf(child))
                            continue;
                        const auto& before = kids(q - qc, j - 1 - jc);
                        if(!before.empty() && before.front().tau + db <= T)
                            runs.push_back({&before, db, cb + child, b, qc, jc});
                    }
            }
            auto& out = kids(q, j);
            const auto keep = [&](const KidStep& c) {
                if(prune.drop(c.cost, j))
                    return;
                if(out.empty() || c.cost < out.back().cost)
                {
                    if(!out.empty() && out.back().tau == c.tau)
                        return; // same tau, higher cost (sorted)
                    out.push_back(c);
                }
            };
            std::uint64_t examined = 0;
            if(tuning.merge)
            {
                // Tournament merge of the runs, Nemhauser-Ullmann style: two
                // staircases merge in linear time and drop their dominated
                // points at once, so the lists shrink as they go up.
                pool.clear();
                spans.clear();
                for(const Run& run : runs)
                {
                    const std::size_t from = pool.size();
                    for(std::size_t i = 0; i < run.before->size() && (*run.before)[i].tau + run.dtau <= T; ++i)
                    {
                        const KidStep k = run.first(i);
                        ++examined;
                        if(!prune.drop(k.cost, j))
                            pool.push_back(k);
                    }
                    if(pool.size() > from)
                        spans.emplace_back(from, pool.size());
                }
                while(spans.size() > 1)
                {
                    next.clear();
                    nextSpans.clear();
                    for(std::size_t k = 0; k < spans.size(); k += 2)
                    {
                        const std::size_t from = next.size();
                        if(k + 1 == spans.size())
                            next.insert(next.end(), pool.begin() + static_cast<std::ptrdiff_t>(spans[k].first),
                                        pool.begin() + static_cast<std::ptrdiff_t>(spans[k].second));
                        else
                        {
                            auto [a, ae] = spans[k];
                            auto [b, be] = spans[k + 1];
                            while(a < ae || b < be)
                            {
                                const bool takeA = b == be || (a < ae && (pool[a].tau != pool[b].tau ? pool[a].tau < pool[b].tau : pool[a].cost < pool[b].cost));
                                const KidStep& c = takeA ? pool[a++] : pool[b++];
                                if(next.size() == from || c.cost < next.back().cost)
                                    next.push_back(c);
                            }
                        }
                        nextSpans.emplace_back(from, next.size());
                    }
                    std::swap(pool, next);
                    std::swap(spans, nextSpans);
                }
                if(!spans.empty())
                    for(std::size_t i = spans[0].first; i < spans[0].second; ++i)
                        keep(pool[i]);
            }
            else
            {
                candidates.clear();
                for(const Run& run : runs)
                    for(std::size_t i = 0; i < run.before->size() && (*run.before)[i].tau + run.dtau <= T; ++i)
                        candidates.push_back(run.first(i));
                std::ranges::sort(candidates, [](const KidStep& x, const KidStep& y) { return x.tau != y.tau ? x.tau < y.tau : x.cost < y.cost; });
                for(const KidStep& c : candidates)
                    keep(c);
                examined = candidates.size();
            }
            if(stats)
            {
                stats->relaxations += examined;
                stats->states += out.size();
            }
        }
    }

    forest_ = combineTrees(r.p, s, Q, [&](int q, int j) { return root(q, j); }, stats, prune);
    value_ = forest(r.p, s);
}

void ForestProgram::buildNode(int q, int j, int label, Time budget, int parentIndex, LinkForest& out) const
{
    // budget: the node's load limit for its children and its filler.
    const Cost target = label >= 0 ? sub(label, q, j) : root(q, j);
    const int own = label >= 0 ? 1 : 0;
    const Cost labelCost = label >= 0 ? r_.c[at(label)] : 0;
    for(int rr = 1; rr + own <= j && rr <= G_.maxLandings(); rr += 2)
    {
        const int jk = j - own - rr;
        const auto& steps = kids(q - 1, jk);
        for(std::size_t i = 0; i < steps.size(); ++i)
        {
            const Cost filler = G_(rr, budget - steps[i].tau);
            if(isInf(filler) || labelCost + steps[i].cost + filler != target)
                continue;
            const int index = static_cast<int>(out.planes.size());
            out.planes.push_back({G_.witness(rr, budget - steps[i].tau), parentIndex, label});
            buildKids(q - 1, jk, static_cast<int>(i), index, out);
            return;
        }
    }
    throw std::logic_error("ForestProgram::reconstruct: no decomposition of a tree node");
}

void ForestProgram::buildKids(int q, int j, int step, int parentIndex, LinkForest& out) const
{
    const KidStep& k = kids(q, j)[at(step)];
    if(k.b < 0)
        return; // the empty multiset
    buildNode(k.qc, k.jc, k.b, T_ - r_.pick[at(k.b)], parentIndex, out);
    buildKids(q - k.qc, j - 1 - k.jc, k.previous, parentIndex, out);
}

LinkForest ForestProgram::reconstruct() const
{
    if(isInf(value_))
        throw std::invalid_argument("ForestProgram::reconstruct: the level is infeasible");
    LinkForest out;
    int planes = r_.p, J = s_;
    while(planes > 0)
    {
        bool found = false;
        for(int q = 1; q <= std::min(Q_, planes) && !found; ++q)
            for(int j = 1; j <= J && !found; ++j)
            {
                const Cost tree = root(q, j), rest = forest(planes - q, J - j);
                if(isInf(tree) || isInf(rest) || tree + rest != forest(planes, J))
                    continue;
                buildNode(q, j, -1, T_, -1, out);
                planes -= q;
                J -= j;
                found = true;
            }
        if(!found)
            throw std::logic_error("ForestProgram::reconstruct: no decomposition of the forest");
    }
    return out;
}

Cost forestCost(const ReducedInstance& r, const OnePlaneTable& G, Time T, int maxTreePlanes, LevelStats* stats, const ForestTuning& tuning)
{
    return ForestProgram(r, G, T, maxTreePlanes, stats, tuning).value();
}
} // namespace zeno
