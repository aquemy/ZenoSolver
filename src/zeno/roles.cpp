#include <zeno/roles.hpp>

#include <algorithm>
#include <cstdint>
#include <functional>
#include <iterator>
#include <limits>
#include <map>
#include <numeric>
#include <stdexcept>
#include <unordered_map>

namespace zeno
{
namespace
{
std::size_t at(int v) { return static_cast<std::size_t>(v); }

/// State index of BalancedRoles' fast path: open addressing with linear
/// probing over the packed keys, which never reach the sentinel ~0 (their
/// span is checked to stay below 2^126).
class FlatIndex
{
public:
    explicit FlatIndex(std::size_t expected) { grow(std::max<std::size_t>(16, 2 * expected)); }

    /// The value stored for `key`, after storing `value` if it was absent.
    std::pair<std::size_t, bool> tryEmplace(RoleKey key, std::size_t value)
    {
        if(2 * (size_ + 1) > keys_.size())
            grow(2 * keys_.size());
        for(std::size_t h = slot(key);; h = (h + 1) & mask_)
        {
            if(keys_[h] == key)
                return {values_[h], false};
            if(keys_[h] == kEmpty)
            {
                keys_[h] = key;
                values_[h] = value;
                ++size_;
                return {value, true};
            }
        }
    }

    [[nodiscard]] const std::size_t* find(RoleKey key) const
    {
        for(std::size_t h = slot(key);; h = (h + 1) & mask_)
        {
            if(keys_[h] == key)
                return &values_[h];
            if(keys_[h] == kEmpty)
                return nullptr;
        }
    }

private:
    static constexpr RoleKey kEmpty = ~RoleKey{0};

    [[nodiscard]] std::size_t slot(RoleKey key) const noexcept
    {
        // SplitMix64's finaliser on the two halves.
        std::uint64_t x = static_cast<std::uint64_t>(key) ^ (static_cast<std::uint64_t>(key >> 64) * 0x9e3779b97f4a7c15ull);
        x ^= x >> 30;
        x *= 0xbf58476d1ce4e5b9ull;
        x ^= x >> 27;
        x *= 0x94d049bb133111ebull;
        x ^= x >> 31;
        return static_cast<std::size_t>(x) & mask_;
    }

    void grow(std::size_t capacity)
    {
        std::size_t c = 16;
        while(c < capacity)
            c *= 2;
        std::vector<RoleKey> oldKeys(c, kEmpty);
        std::vector<std::size_t> oldValues(c, 0);
        std::swap(oldKeys, keys_);
        std::swap(oldValues, values_);
        mask_ = c - 1;
        size_ = 0;
        for(std::size_t i = 0; i < oldKeys.size(); ++i)
            if(oldKeys[i] != kEmpty)
                tryEmplace(oldKeys[i], oldValues[i]);
    }

    std::vector<RoleKey> keys_;
    std::vector<std::size_t> values_;
    std::size_t mask_ = 0, size_ = 0;
};
} // namespace

BalancedRoles::BalancedRoles(const ReducedInstance& r, const OnePlaneTable& fill, Time T, std::size_t stateLimit, std::size_t workLimit,
                             Cost target, const std::vector<std::vector<Cost>>* remaining, bool fast,
                             std::chrono::steady_clock::time_point deadline)
    : r_(r)
    , fill_(fill)
    , T_(T)
    , target_(target)
{
    const int n = r.n(), s = r.landings(), links = r.t - r.p;
    // The clock, read once every 4096 calls: past the deadline the program
    // gives up, as at its limits.
    const bool timed = deadline != std::chrono::steady_clock::time_point::max();
    std::size_t ticks = 0;
    const auto late = [&] {
        if(!timed || (++ticks & 4095) != 0 || std::chrono::steady_clock::now() < deadline)
            return false;
        complete_ = false;
        timedOut_ = true;
        return true;
    };
    // Plane imbalances: every Delta with ||Delta||_1 <= t - p whose
    // drop-offs and pick-ups fit in T.
    std::vector<int> delta(at(n), 0);
    std::function<void(int, int, Time, Cost)> enumerate = [&](int i, int left, Time load, Cost cost) {
        if(!complete_)
            return;
        if(i == n)
        {
            options_.push_back({delta, load, cost, links - left});
            if(options_.size() > stateLimit)
                complete_ = false;
            late();
            return;
        }
        for(int v = -left; v <= left; ++v)
        {
            const Time w = v > 0 ? r.drop[at(i)] * v : r.pick[at(i)] * -v;
            if(load + w > T)
                continue;
            delta[at(i)] = v;
            enumerate(i + 1, left - (v < 0 ? -v : v), load + w, cost + r.c[at(i)] * (v < 0 ? -v : v));
        }
        delta[at(i)] = 0;
    };
    enumerate(0, links, 0, 0);
    if(!complete_)
        return;
    // Fast path: every plane flies at least one crossing, so an option that
    // leaves no room for one within T is never taken.
    if(fast)
        std::erase_if(options_, [&](const Option& o) { return fill.maxLandings() < 1 || isInf(fill(1, T - o.load)); });
    // Fast path: options by increasing least plane cost (the option and one
    // crossing: an odd number of crossings costs at least one, costs being
    // nonnegative), so the loop over them can stop at the first one that
    // cannot beat the target.
    const auto planeCost = [&](const Option& o) { return o.cost + fill(1, T - o.load); };
    if(fast)
        std::ranges::stable_sort(options_, [&](const Option& x, const Option& y) { return planeCost(x) < planeCost(y); });
    std::vector<Cost> leastPlane(fast ? options_.size() : 0);
    for(std::size_t o = 0; o < leastPlane.size(); ++o)
        leastPlane[o] = planeCost(options_[o]);
    // The least cost of q more planes: remaining[q][m] over m, and at least
    // one landing each.
    const Cost cminAll = *std::ranges::min_element(r.c);
    std::vector<Cost> restLeast(at(r.p + 1), 0);
    for(int q = 0; q <= r.p; ++q)
    {
        restLeast[at(q)] = static_cast<Cost>(q) * cminAll;
        if(remaining)
        {
            Cost least = kInfCost;
            for(Cost c : (*remaining)[at(q)])
                least = std::min(least, c);
            restLeast[at(q)] = std::max(restLeast[at(q)], least);
        }
    }

    // Layers over planes: state (imbalance, landings so far), packed into one
    // 128-bit key = landings + (s + 1) * sum_i (v_i + links) * B^i with
    // B = 2 links + 1, so a plane's option shifts the key by a constant.
    using Key = RoleKey;
    const auto B = static_cast<Key>(2 * links + 1);
    {
        // Give up when the key does not fit (about 30 cities for t - p = 6).
        Key span = static_cast<Key>(s + 1);
        for(int i = 0; i < n; ++i)
        {
            if(span > (~Key{0}) / (4 * B))
            {
                complete_ = false;
                return;
            }
            span *= B;
        }
    }
    std::vector<Key> power(at(n));
    {
        Key pw = static_cast<Key>(s + 1);
        for(int i = 0; i < n; ++i)
        {
            power[at(i)] = pw;
            pw *= B;
        }
    }
    Key zero = 0;
    for(int i = 0; i < n; ++i)
        zero += static_cast<Key>(links) * power[at(i)];
    // Per option: the key shift, as the sum of the positive and of the
    // negative parts (unsigned arithmetic).
    std::vector<Key> up(options_.size(), 0), down(options_.size(), 0);
    for(std::size_t o = 0; o < options_.size(); ++o)
        for(int i = 0; i < n; ++i)
        {
            const int delta = options_[o].delta[at(i)];
            (delta > 0 ? up[o] : down[o]) += static_cast<Key>(delta > 0 ? delta : -delta) * power[at(i)];
        }
    struct KeyHash
    {
        std::size_t operator()(Key k) const noexcept
        {
            const auto lo = static_cast<std::uint64_t>(k), hi = static_cast<std::uint64_t>(k >> 64);
            return std::hash<std::uint64_t>{}(lo ^ (hi * 0x9e3779b97f4a7c15ull));
        }
    };
    // Fast path: each option's nonzero cities, and an index of the options by
    // their imbalance alone (key sum_i (delta_i + links) B^i), so the last plane,
    // which must cancel the imbalance, is found by one lookup.
    std::vector<std::vector<std::pair<int, int>>> support(fast ? options_.size() : 0);
    FlatIndex byDelta(fast ? options_.size() : 0);
    std::vector<Key> unit(at(n));
    {
        Key u = 1;
        for(int i = 0; i < n; ++i)
        {
            unit[at(i)] = u;
            u *= B;
        }
    }
    if(fast)
        for(std::size_t o = 0; o < options_.size(); ++o)
        {
            Key dk = 0;
            for(int i = 0; i < n; ++i)
            {
                const int d = options_[o].delta[at(i)];
                if(d != 0)
                    support[o].emplace_back(i, d);
                dk += static_cast<Key>(d + links) * unit[at(i)];
            }
            byDelta.tryEmplace(dk, o);
        }
    const Cost cmin = *std::ranges::min_element(r.c);

    keys_.assign(at(r.p + 1), {});
    layers_.assign(at(r.p + 1), {});
    keys_[0].push_back(zero);
    layers_[0].push_back({0, -1, 0, 0});
    std::size_t states = 1, work = 0;
    // states() and work(), however the program ends.
    struct Record
    {
        std::size_t& states;
        std::size_t& work;
        std::size_t& keptStates;
        std::size_t& keptWork;
        ~Record()
        {
            keptStates = states;
            keptWork = work;
        }
    } record{states, work, states_, work_};
    std::vector<int> v(at(n));
    // Fast path with four planes or more: the layers up to b = ceil(p / 2)
    // planes only, and the configurations of p planes as a state of layer b
    // joined to one of layer a = p - b with the opposite imbalance and the
    // other landings (the planes are interchangeable: any a of the p planes
    // form a state of layer a). This replaces the layers b + 1 .. p, whose
    // work is their states times the options.
    joined_ = fast && r.p >= 4;
    const int half = joined_ ? (r.p + 1) / 2 : r.p;
    for(int k = 1; k <= half; ++k)
    {
        std::unordered_map<Key, std::size_t, KeyHash> index;
        FlatIndex flat(fast ? layers_[at(k - 1)].size() : 0);
        auto& keys = keys_[at(k)];
        auto& layer = layers_[at(k)];
        const auto& prevKeys = keys_[at(k - 1)];
        const auto& prev = layers_[at(k - 1)];
        const int planesLeft = r.p - k; // planes after this one, at least one landing each
        for(std::size_t st = 0; st < prev.size(); ++st)
        {
            if(late())
                return;
            // Decode the imbalance and the landings of the state.
            const Key key = prevKeys[st];
            const int j = static_cast<int>(key % static_cast<Key>(s + 1));
            Key rest = key / static_cast<Key>(s + 1);
            int normV = 0;
            Cost weightV = 0; // sum_i |v_i| c_i
            for(int i = 0; i < n; ++i)
            {
                v[at(i)] = static_cast<int>(rest % B) - links;
                const int a = v[at(i)] < 0 ? -v[at(i)] : v[at(i)];
                normV += a;
                weightV += static_cast<Cost>(a) * r.c[at(i)];
                rest /= B;
            }
            if(!fast)
            {
                // As before the fast path: every option counts, checked before the state.
                work += options_.size();
                if(work > workLimit)
                {
                    complete_ = false;
                    return;
                }
            }
            // Plane k takes option o: the new imbalance, then an odd number of crossings.
            const auto tryOption = [&](std::size_t o) -> bool {
                const Option& opt = options_[o];
                int norm = 0;
                Cost weight = 0; // sum_i |v_i + delta_i| c_i, fast path only
                if(fast)
                {
                    norm = normV;
                    weight = weightV;
                    for(const auto& [i, d] : support[o])
                    {
                        const int before = v[at(i)], after = before + d;
                        const int change = (after < 0 ? -after : after) - (before < 0 ? -before : before);
                        norm += change;
                        weight += static_cast<Cost>(change) * r.c[at(i)];
                    }
                }
                else
                    for(int i = 0; i < n; ++i)
                    {
                        const int x = v[at(i)] + opt.delta[at(i)];
                        norm += x < 0 ? -x : x;
                    }
                // At most t - p links in all, and the last state must be 0.
                if(norm > links || (planesLeft == 0 && norm != 0))
                    return true;
                const Key moved = key + up[o] - down[o];
                for(int cr = 1; j + opt.landings + cr + planesLeft <= s && cr <= fill.maxLandings(); cr += 2)
                {
                    const Cost crossings = fill(cr, T - opt.load);
                    if(isInf(crossings))
                        break;
                    const int landings = j + opt.landings + cr;
                    if(planesLeft == 0 && landings != s)
                        continue;
                    const Cost cost = prev[st].cost + opt.cost + crossings;
                    if(!isInf(target) &&
                       (cost >= target || (remaining && addCost(cost, (*remaining)[at(planesLeft)][at(s - landings)]) >= target)))
                        continue;
                    // Fast path: the planes still to come cancel the imbalance,
                    // |v_i| landings at c_i, and their other landings cost c_min
                    // or more (the balance bound of searchGap).
                    if(fast && (norm > s - landings ||
                                (!isInf(target) && cost + weight + static_cast<Cost>(s - landings - norm) * cmin >= target)))
                        continue;
                    const Key next = moved + static_cast<Key>(landings - j);
                    const auto [where, fresh] = fast ? flat.tryEmplace(next, layer.size()) : [&] {
                        const auto [it, inserted] = index.try_emplace(next, layer.size());
                        return std::pair<std::size_t, bool>(it->second, inserted);
                    }();
                    if(fresh)
                    {
                        keys.push_back(next);
                        layer.push_back({cost, static_cast<int>(o), cr, st});
                        if(++states > stateLimit)
                        {
                            complete_ = false;
                            return false;
                        }
                    }
                    else if(cost < layer[where].cost)
                        layer[where] = {cost, static_cast<int>(o), cr, st};
                }
                return true;
            };
            if(fast && planesLeft == 0)
            {
                // The last plane cancels the imbalance: delta = -v.
                Key need = 0;
                for(int i = 0; i < n; ++i)
                    need += static_cast<Key>(-v[at(i)] + links) * unit[at(i)];
                ++work;
                if(const std::size_t* o = byDelta.find(need); o && !tryOption(*o))
                    return;
                continue;
            }
            for(std::size_t o = 0; o < options_.size(); ++o)
            {
                // Options by increasing least plane cost: none after this one
                // beats the target, with the planes still to come.
                if(fast && !isInf(target) && addCost(prev[st].cost + leastPlane[o], restLeast[at(planesLeft)]) >= target)
                    break;
                work += fast ? 1 : 0;
                if(!tryOption(o))
                    return;
            }
            if(fast && work > workLimit)
            {
                complete_ = false;
                return;
            }
        }
    }
    value_ = isInf(target) ? kInfCost : target;
    if(joined_)
    {
        // Join: a state (v, j) of layer b with the state (-v, s - j) of layer a.
        const int a = r.p - half;
        const auto& keysA = keys_[at(a)];
        FlatIndex byKey(keysA.size());
        for(std::size_t st = 0; st < keysA.size(); ++st)
            byKey.tryEmplace(keysA[st], st);
        const auto& keysB = keys_[at(half)];
        const auto& layerA = layers_[at(a)];
        const auto& layerB = layers_[at(half)];
        for(std::size_t st = 0; st < keysB.size(); ++st)
        {
            if(late())
                return;
            const Key key = keysB[st];
            const int j = static_cast<int>(key % static_cast<Key>(s + 1));
            Key rest = key / static_cast<Key>(s + 1);
            // The opposite imbalance: v_i + links becomes links - v_i.
            Key other = static_cast<Key>(s - j);
            for(int i = 0; i < n; ++i)
            {
                const auto shifted = static_cast<int>(rest % B); // v_i + links
                other += static_cast<Key>(2 * links - shifted) * power[at(i)];
                rest /= B;
            }
            ++work;
            if(const std::size_t* u = byKey.find(other))
            {
                const Cost cost = addCost(layerB[st].cost, layerA[*u].cost);
                if(cost < value_)
                {
                    value_ = cost;
                    final_ = st;
                    finalOther_ = *u;
                }
            }
        }
        return;
    }
    const Key done = zero + static_cast<Key>(s);
    const auto& keys = keys_[at(r.p)];
    for(std::size_t st = 0; st < keys.size(); ++st)
        if(keys[st] == done && layers_[at(r.p)][st].cost < value_)
        {
            value_ = layers_[at(r.p)][st].cost;
            final_ = st;
        }
}

RoleConfig BalancedRoles::reconstruct() const
{
    if(!optimal() || isInf(value_))
        throw std::invalid_argument("BalancedRoles::reconstruct: no configuration");
    RoleConfig config;
    // The planes of a chain of states, from layer `top` down to layer 0.
    const auto planes = [&](int top, std::size_t st) {
    for(int k = top; k >= 1; --k)
    {
        const Entry& e = layers_[at(k)][st];
        const Option& opt = options_[at(e.option)];
        std::vector<int> drops, picks;
        for(int i = 0; i < r_.n(); ++i)
            for(int c = 0; c < (opt.delta[at(i)] < 0 ? -opt.delta[at(i)] : opt.delta[at(i)]); ++c)
                (opt.delta[at(i)] > 0 ? drops : picks).push_back(i);
        config.drops.push_back(std::move(drops));
        config.picks.push_back(std::move(picks));
        config.crossings.push_back(fill_.witness(e.crossings, T_ - opt.load));
        st = e.parent;
    }
    };
    if(joined_)
    {
        const int half = (r_.p + 1) / 2;
        planes(half, final_);
        planes(r_.p - half, finalOther_);
    }
    else
        planes(r_.p, final_);
    return config;
}

RoleRelaxation::RoleRelaxation(const ReducedInstance& r, Time maxLevel)
    : r_(r)
    , maxLevel_(maxLevel)
    , stairs_(at(r.maxGroup() + 1))
    , total_(r.fill, r.c, r.landings(), static_cast<Time>(r.p) * maxLevel, OnePlaneTable::Layout::Staircase)
{
    stairs_[0][0].push_back({0, 0});
    std::vector<Stair> candidates;
    for(int m = 1; m <= r.maxGroup(); ++m)
        for(int parity = 0; parity < 2; ++parity)
        {
            candidates.clear();
            const auto extend = [&](const std::vector<Stair>& from, const std::vector<Time>& weight) {
                for(int i = 0; i < r.n(); ++i)
                    for(const Stair& st : from)
                    {
                        const Time load = st.load + weight[at(i)];
                        if(load > maxLevel)
                            break;
                        candidates.push_back({load, st.cost + r.c[at(i)]});
                    }
            };
            extend(stairs_[at(m - 1)][at(1 - parity)], r.fill); // one more crossing
            extend(stairs_[at(m - 1)][at(parity)], r.low);      // one more drop-off or pick-up
            std::ranges::sort(candidates, [](const Stair& x, const Stair& y) { return x.load != y.load ? x.load < y.load : x.cost < y.cost; });
            auto& out = stairs_[at(m)][at(parity)];
            for(const Stair& st : candidates)
                if((out.empty() || st.cost < out.back().cost) && (out.empty() || out.back().load != st.load))
                    out.push_back(st);
        }
}

Cost RoleRelaxation::oddGroup(int m, Time T) const
{
    if(T < 0 || m < 1 || m > r_.maxGroup())
        return kInfCost;
    if(T > maxLevel_)
        throw std::invalid_argument("RoleRelaxation: level above the table");
    const auto& steps = stairs_[at(m)][1];
    const auto it = std::upper_bound(steps.begin(), steps.end(), T, [](Time v, const Stair& st) { return v < st.load; });
    return it == steps.begin() ? kInfCost : std::prev(it)->cost;
}

Cost RoleRelaxation::bound(Time T) const
{
    if(T < 0)
        return kInfCost;
    const int p = r_.p, s = r_.landings();
    std::vector<Cost> best(at(s + 1), kInfCost), next;
    best[0] = 0;
    for(int k = 0; k < p; ++k)
    {
        next.assign(at(s + 1), kInfCost);
        for(int j = 0; j < s; ++j)
        {
            if(isInf(best[at(j)]))
                continue;
            for(int m = 1; j + m <= s; ++m)
            {
                const Cost g = oddGroup(m, T);
                if(!isInf(g))
                    next[at(j + m)] = std::min(next[at(j + m)], best[at(j)] + g);
            }
        }
        best.swap(next);
    }
    return std::max(best[at(s)], total_(s, static_cast<Time>(p) * T));
}

std::vector<std::vector<Cost>> remainingPlanesBound(const ReducedInstance& r, const RoleRelaxation& roles, Time T)
{
    std::vector<std::vector<Cost>> remaining(at(r.p + 1), std::vector<Cost>(at(r.landings() + 1), kInfCost));
    remaining[0][0] = 0;
    for(int q = 1; q <= r.p; ++q)
        for(int j = 0; j <= r.landings(); ++j)
            for(int m = 1; m <= std::min(j, r.maxGroup()); ++m)
                remaining[at(q)][at(j)] = std::min(remaining[at(q)][at(j)], addCost(remaining[at(q - 1)][at(j - m)], roles.oddGroup(m, T)));
    return remaining;
}

namespace
{
/// The Lagrangian value at mu, and (optionally) a subgradient: drop-offs
/// minus pick-ups per city in a minimiser.
Cost lagrangianEvaluate(const ReducedInstance& r, Time T, const std::vector<Cost>& mu, std::size_t cellLimit, std::vector<Cost>* subgradient)
{
    const int n = r.n(), M = r.maxGroup(), s = r.landings();
    if(T < 0)
        return kInfCost;
    const auto W = static_cast<std::size_t>(T + 1);
    if(2 * at(M + 1) * W > cellLimit)
        return std::numeric_limits<Cost>::min();
    // H[par][m][w]: cheapest m landings of exact load w with crossing parity par.
    std::vector<Cost> H(2 * at(M + 1) * W, kInfCost);
    const auto cell = [&](int par, int m, std::size_t w) -> Cost& { return H[(at(par) * at(M + 1) + at(m)) * W + w]; };
    cell(0, 0, 0) = 0;
    const auto relax = [&](int par, int m, std::size_t w, int from, Time weight, Cost cost) {
        if(static_cast<std::size_t>(weight) > w)
            return;
        const Cost before = cell(from, m - 1, w - static_cast<std::size_t>(weight));
        if(!isInf(before))
            cell(par, m, w) = std::min(cell(par, m, w), before + cost);
    };
    for(int m = 1; m <= M; ++m)
        for(int par = 0; par < 2; ++par)
            for(std::size_t w = 0; w < W; ++w)
                for(int x = 0; x < n; ++x)
                {
                    relax(par, m, w, 1 - par, r.fill[at(x)], r.c[at(x)]);
                    relax(par, m, w, par, r.drop[at(x)], r.c[at(x)] + mu[at(x)]);
                    relax(par, m, w, par, r.pick[at(x)], r.c[at(x)] - mu[at(x)]);
                }
    std::vector<Cost> group(at(M + 1), kInfCost);
    std::vector<std::size_t> groupLoad(at(M + 1), 0);
    for(int m = 1; m <= M; ++m)
        for(std::size_t w = 0; w < W; ++w)
            if(cell(1, m, w) < group[at(m)])
            {
                group[at(m)] = cell(1, m, w);
                groupLoad[at(m)] = w;
            }
    std::vector<std::vector<Cost>> plan(at(r.p + 1), std::vector<Cost>(at(s + 1), kInfCost));
    std::vector<std::vector<int>> size(at(r.p + 1), std::vector<int>(at(s + 1), 0));
    plan[0][0] = 0;
    for(int k = 1; k <= r.p; ++k)
        for(int j = 0; j < s; ++j)
            if(!isInf(plan[at(k - 1)][at(j)]))
                for(int m = 1; m <= M && j + m <= s; ++m)
                    if(!isInf(group[at(m)]) && plan[at(k - 1)][at(j)] + group[at(m)] < plan[at(k)][at(j + m)])
                    {
                        plan[at(k)][at(j + m)] = plan[at(k - 1)][at(j)] + group[at(m)];
                        size[at(k)][at(j + m)] = m;
                    }
    const Cost value = plan[at(r.p)][at(s)];
    if(isInf(value) || !subgradient)
        return value;
    subgradient->assign(at(n), 0);
    int j = s;
    for(int k = r.p; k >= 1; --k)
    {
        int m = size[at(k)][at(j)];
        j -= m;
        int par = 1;
        std::size_t w = groupLoad[at(m)];
        for(; m > 0; --m)
        {
            bool found = false;
            const Cost here = cell(par, m, w);
            for(int x = 0; x < n && !found; ++x)
            {
                const auto attempt = [&](int from, Time weight, Cost cost, int dg) {
                    if(found || static_cast<std::size_t>(weight) > w)
                        return;
                    const Cost before = cell(from, m - 1, w - static_cast<std::size_t>(weight));
                    if(!isInf(before) && before + cost == here)
                    {
                        (*subgradient)[at(x)] += dg;
                        par = from;
                        w -= static_cast<std::size_t>(weight);
                        found = true;
                    }
                };
                attempt(1 - par, r.fill[at(x)], r.c[at(x)], 0);
                attempt(par, r.drop[at(x)], r.c[at(x)] + mu[at(x)], 1);
                attempt(par, r.pick[at(x)], r.c[at(x)] - mu[at(x)], -1);
            }
            if(!found)
                throw std::logic_error("lagrangianRoles: inconsistent table");
        }
    }
    return value;
}
} // namespace

Cost lagrangianValue(const ReducedInstance& r, Time T, const std::vector<Cost>& mu, std::size_t cellLimit)
{
    if(mu.size() != at(r.n()))
        throw std::invalid_argument("lagrangianValue: one multiplier per city is required");
    return lagrangianEvaluate(r, T, mu, cellLimit, nullptr);
}

LagrangianBound lagrangianRoles(const ReducedInstance& r, Time T, Cost target, int iterations, std::size_t cellLimit)
{
    const int n = r.n();
    std::vector<Cost> mu(at(n), 0), g;
    const Cost bound = static_cast<Cost>(r.landings()) * *std::ranges::max_element(r.c) + 1;
    LagrangianBound best{std::numeric_limits<Cost>::min(), mu};
    for(int it = 0; it < iterations; ++it)
    {
        const Cost value = lagrangianEvaluate(r, T, mu, cellLimit, &g);
        if(value == std::numeric_limits<Cost>::min())
            return best; // too large for the dense knapsack
        best.iterations = it + 1;
        if(value > best.value)
        {
            best.value = value;
            best.multipliers = mu;
        }
        if(isInf(value) || best.value >= target)
            break;
        Cost norm = 0;
        for(Cost v : g)
            norm += v * v;
        if(norm == 0)
            break; // the minimiser is balanced: the bound is the balanced optimum
        // Polyak step towards the target, at least one unit; multipliers stay
        // within [-bound, bound] (beyond it no landing pays off, and every cost
        // of the tables stays far from overflow).
        const Cost gap = isInf(target) ? 1 : target - value;
        const Cost step = std::clamp<Cost>(gap / norm, 1, bound);
        for(int x = 0; x < n; ++x)
            mu[at(x)] = std::clamp<Cost>(mu[at(x)] + step * g[at(x)], -bound, bound);
    }
    return best;
}

std::optional<Plan> scheduleRoles(const Instance& instance, const ReducedInstance& r, const RoleConfig& config, std::size_t budget)
{
    const std::size_t p = config.drops.size();
    const int goal = instance.n() + 1;
    const auto location = [&](int city) { return r.original[at(city)] + 1; };
    const auto west = [&](int city) { return instance.d[at(r.original[at(city)])]; };
    const auto east = [&](int city) { return instance.dbar[at(r.original[at(city)])]; };

    std::size_t passengers = 0;
    for(std::size_t k = 0; k < p; ++k)
    {
        if(config.crossings[k].size() % 2 == 0)
            return std::nullopt;
        passengers += config.drops[k].size() + (config.crossings[k].size() + 1) / 2;
    }
    if(passengers != static_cast<std::size_t>(instance.t))
        return std::nullopt;

    // Current orders and matching: drops[k] and picks[k] in order; match[k][l]
    // = (plane, position) of the drop-off whose passenger pick-up l collects.
    std::vector<std::vector<int>> drops = config.drops, picks = config.picks;
    std::vector<std::vector<std::pair<std::size_t, std::size_t>>> match(p);

    const auto evaluate = [&](Plan* out) -> Time {
        // Drop-offs never wait: availability of each dropped passenger.
        std::vector<std::vector<Time>> available(p);
        std::vector<Time> phase1(p, 0);
        for(std::size_t k = 0; k < p; ++k)
        {
            Time now = 0;
            for(int x : drops[k])
            {
                available[k].push_back(now + west(x));
                now += 2 * west(x);
            }
            phase1[k] = now;
        }
        Time makespan = 0;
        std::vector<std::vector<int>> dropPassenger(p);
        int next = 0;
        if(out)
        {
            out->planes.assign(p, {});
            for(std::size_t k = 0; k < p; ++k)
                for(std::size_t j = 0; j < drops[k].size(); ++j)
                    dropPassenger[k].push_back(next++);
        }
        for(std::size_t k = 0; k < p; ++k)
        {
            auto* legs = out ? &out->planes[k] : nullptr;
            Time now = 0;
            for(std::size_t j = 0; j < drops[k].size(); ++j)
            {
                const int x = drops[k][j];
                if(legs)
                {
                    legs->push_back({0, location(x), now, now + west(x), dropPassenger[k][j]});
                    legs->push_back({location(x), 0, now + west(x), now + 2 * west(x), -1});
                }
                now += 2 * west(x);
            }
            const auto& cr = config.crossings[k];
            for(std::size_t i = 0; i < cr.size(); ++i)
            {
                const int x = cr[i];
                if(legs)
                {
                    if(i % 2 == 0)
                    {
                        const int passenger = next++;
                        legs->push_back({0, location(x), now, now + west(x), passenger});
                        legs->push_back({location(x), goal, now + west(x), now + west(x) + east(x), passenger});
                    }
                    else
                    {
                        legs->push_back({goal, location(x), now, now + east(x), -1});
                        legs->push_back({location(x), 0, now + east(x), now + east(x) + west(x), -1});
                    }
                }
                now += west(x) + east(x);
            }
            for(std::size_t l = 0; l < picks[k].size(); ++l)
            {
                const int y = picks[k][l];
                const auto [u, j] = match[k][l];
                const Time arrive = now + east(y);
                const Time leave = std::max(arrive, available[u][j]);
                if(legs)
                {
                    legs->push_back({goal, location(y), now, arrive, -1});
                    legs->push_back({location(y), goal, leave, leave + east(y), dropPassenger[u][j]});
                }
                now = leave + east(y);
            }
            makespan = std::max(makespan, now);
        }
        return makespan;
    };

    // Initial matching: per city, pick-ups in plane order take drop-offs in plane order.
    const auto matchInOrder = [&] {
        std::map<int, std::vector<std::pair<std::size_t, std::size_t>>> pool;
        for(std::size_t k = 0; k < p; ++k)
            for(std::size_t j = 0; j < drops[k].size(); ++j)
                pool[drops[k][j]].push_back({k, j});
        std::map<int, std::size_t> used;
        for(std::size_t k = 0; k < p; ++k)
        {
            match[k].clear();
            for(int y : picks[k])
            {
                auto& candidates = pool[y];
                if(used[y] >= candidates.size())
                    return false;
                match[k].push_back(candidates[used[y]++]);
            }
        }
        return true;
    };
    if(!matchInOrder())
        return std::nullopt;

    // Local search: start from availability-sorted pick-ups and improve by
    // swapping drop-off orders, pick-up orders and matched passengers, up to
    // `budget` evaluations.
    const auto sortPicks = [&] {
        for(std::size_t k = 0; k < p; ++k)
        {
            std::vector<std::size_t> idx(picks[k].size());
            std::iota(idx.begin(), idx.end(), 0);
            std::vector<Time> avail;
            for(const auto& [u, j] : match[k])
            {
                Time t0 = 0;
                for(std::size_t q = 0; q < j; ++q)
                    t0 += 2 * west(drops[u][q]);
                avail.push_back(t0 + west(drops[u][j]));
            }
            std::ranges::stable_sort(idx, [&](std::size_t a, std::size_t b) { return avail[a] < avail[b]; });
            std::vector<int> np;
            std::vector<std::pair<std::size_t, std::size_t>> nm;
            for(std::size_t i : idx)
            {
                np.push_back(picks[k][i]);
                nm.push_back(match[k][i]);
            }
            picks[k] = std::move(np);
            match[k] = std::move(nm);
        }
    };
    sortPicks();
    Time best = evaluate(nullptr);
    std::size_t evaluations = 1;
    bool improved = true;
    while(improved && evaluations < budget)
    {
        improved = false;
        const auto attempt = [&](const auto& apply, const auto& undo) {
            apply();
            const Time m = evaluate(nullptr);
            ++evaluations;
            if(m < best)
            {
                best = m;
                improved = true;
                return true;
            }
            undo();
            return false;
        };
        for(std::size_t k = 0; k < p && evaluations < budget; ++k)
        {
            // Swap two drop-offs of plane k (renumber the matches pointing at them).
            for(std::size_t a = 0; a < drops[k].size(); ++a)
                for(std::size_t b = a + 1; b < drops[k].size(); ++b)
                {
                    const auto swapDrops = [&] {
                        std::swap(drops[k][a], drops[k][b]);
                        for(auto& m : match)
                            for(auto& [u, j] : m)
                                if(u == k && (j == a || j == b))
                                    j = j == a ? b : a;
                    };
                    attempt(swapDrops, swapDrops);
                }
            // Swap two pick-ups of plane k (with their matches).
            for(std::size_t a = 0; a < picks[k].size(); ++a)
                for(std::size_t b = a + 1; b < picks[k].size(); ++b)
                {
                    const auto swapPicks = [&] {
                        std::swap(picks[k][a], picks[k][b]);
                        std::swap(match[k][a], match[k][b]);
                    };
                    attempt(swapPicks, swapPicks);
                }
        }
        // Exchange the passengers of two pick-ups in the same city.
        for(std::size_t k = 0; k < p && evaluations < budget; ++k)
            for(std::size_t a = 0; a < picks[k].size(); ++a)
                for(std::size_t k2 = k; k2 < p; ++k2)
                    for(std::size_t b = (k2 == k ? a + 1 : 0); b < picks[k2].size(); ++b)
                        if(picks[k][a] == picks[k2][b])
                        {
                            const auto exchange = [&] { std::swap(match[k][a], match[k2][b]); };
                            attempt(exchange, exchange);
                        }
    }
    Plan plan;
    evaluate(&plan);
    const PlanCheck check = checkPlan(instance, plan);
    if(!check.ok || check.makespan != best)
        throw std::logic_error("scheduleRoles: the schedule fails its check: " + (check.ok ? std::string("makespan") : check.error));
    return plan;
}
} // namespace zeno
