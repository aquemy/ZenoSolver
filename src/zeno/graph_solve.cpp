// Solving an instance on a flight graph (zeno/graph_solve.hpp): the plans of
// the thread configurations on the graph and of the metric closure, the linear
// program of the prices on the graph with boxes of landings, and the search of
// trees of case splits.
#include <zeno/graph_solve.hpp>

#include <zeno/ns.hpp>
#include <zeno/solve.hpp>

#include "price_lp.hpp"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <functional>
#include <limits>
#include <map>
#include <numeric>
#include <stdexcept>

namespace zeno
{
namespace
{
std::size_t at(std::int64_t v) { return static_cast<std::size_t>(v); }

/// The graph as a table: the duration of the flight a -> b, -1 for none.
struct Table
{
    explicit Table(const GraphInstance& g)
        : L(g.n + 2)
        , dur(at(L) * at(L), -1)
    {
        for(auto it = g.flights.rbegin(); it != g.flights.rend(); ++it)
            dur[at(it->from) * at(L) + at(it->to)] = it->duration;
        for(int x = 0; x < L; ++x)
            land.push_back(x >= 1 && x <= g.n ? g.c[at(x - 1)] : 0);
    }
    [[nodiscard]] Time operator()(int a, int b) const { return dur[at(a) * at(L) + at(b)]; }
    int L;
    std::vector<Time> dur;
    std::vector<Cost> land; ///< landing cost per location
};

// ---------------------------------------------------------------------------
// Ways: the Pareto-optimal paths (duration, landing cost) between two locations
// ---------------------------------------------------------------------------

struct Way
{
    Time duration = 0;
    Cost cost = 0;
    std::vector<int> stops; ///< the locations it lands in, in order (empty: no flight)
};

/// ways[a * L + b]: the Pareto-optimal paths from a to b, by increasing duration, at most `cap`;
/// the empty way alone for a == b.
std::vector<std::vector<Way>> paretoWays(const Table& T, int cap)
{
    const int L = T.L;
    std::vector<std::vector<Way>> out(at(L) * at(L));
    struct Label
    {
        Time d;
        Cost c;
        int node;
        int pred; ///< index of the previous label, -1 at the source
    };
    for(int a = 0; a < L; ++a)
    {
        std::vector<Label> labels{{0, 0, a, -1}};
        std::vector<std::vector<int>> at_(at(L));
        at_[at(a)].push_back(0);
        std::vector<int> queue{0};
        std::size_t head = 0;
        while(head < queue.size())
        {
            const int li = queue[head++];
            const Label cur = labels[at(li)];
            // A label dominated since it was queued is skipped.
            if(std::ranges::find(at_[at(cur.node)], li) == at_[at(cur.node)].end())
                continue;
            for(int b = 0; b < L; ++b)
            {
                const Time d = T(cur.node, b);
                if(d < 0 || b == a)
                    continue;
                const Label next{cur.d + d, cur.c + T.land[at(b)], b, li};
                auto& here = at_[at(b)];
                bool dominated = false;
                for(int o : here)
                    if(labels[at(o)].d <= next.d && labels[at(o)].c <= next.c)
                        dominated = true;
                if(dominated || here.size() >= 32)
                    continue;
                std::erase_if(here, [&](int o) { return next.d <= labels[at(o)].d && next.c <= labels[at(o)].c; });
                labels.push_back(next);
                here.push_back(static_cast<int>(labels.size() - 1));
                queue.push_back(static_cast<int>(labels.size() - 1));
            }
        }
        for(int b = 0; b < L; ++b)
        {
            auto& list = out[at(a) * at(L) + at(b)];
            if(b == a)
            {
                list.push_back({});
                continue;
            }
            std::vector<int> ids = at_[at(b)];
            std::ranges::sort(ids, [&](int x, int y) { return std::pair(labels[at(x)].d, labels[at(x)].c) < std::pair(labels[at(y)].d, labels[at(y)].c); });
            for(int id : ids)
            {
                if(static_cast<int>(list.size()) >= cap)
                    break;
                Way w{labels[at(id)].d, labels[at(id)].c, {}};
                for(int l = id; labels[at(l)].pred >= 0; l = labels[at(l)].pred)
                    w.stops.push_back(labels[at(l)].node);
                std::ranges::reverse(w.stops);
                list.push_back(std::move(w));
            }
        }
    }
    return out;
}

// ---------------------------------------------------------------------------
// Thread configurations on the graph (Definition 4.1 of doc/theory/general-graphs.md)
// ---------------------------------------------------------------------------

struct RouteFlight
{
    int from = 0, to = 0;
    Time duration = 0;
};

struct ReturnRoute
{
    std::vector<RouteFlight> flights; ///< C_G -> ... -> C_I
    Time duration = 0;
    Cost cost = 0;
};

/// The simple paths from C_G to C_I, the shortest first, at most `cap` (the search stops after
/// `budget` extensions).
std::vector<ReturnRoute> returnRoutes(const Table& T, int cap, std::uint64_t budget, bool& truncated)
{
    const int L = T.L, goal = L - 1;
    std::vector<ReturnRoute> out;
    std::vector<char> seen(at(L), 0);
    std::vector<RouteFlight> path;
    std::uint64_t work = 0;
    const std::function<void(int)> dfs = [&](int x) {
        if(++work > budget || out.size() >= static_cast<std::size_t>(cap) * 8)
            return;
        if(x == 0)
        {
            ReturnRoute r{path, 0, 0};
            for(const RouteFlight& f : path)
            {
                r.duration += f.duration;
                r.cost += T.land[at(f.to)];
            }
            out.push_back(std::move(r));
            return;
        }
        seen[at(x)] = 1;
        for(int b = 0; b < L; ++b)
            if(T(x, b) >= 0 && !seen[at(b)] && (b != goal))
            {
                path.push_back({x, b, T(x, b)});
                dfs(b);
                path.pop_back();
            }
        seen[at(x)] = 0;
    };
    dfs(goal);
    std::ranges::sort(out, [](const ReturnRoute& a, const ReturnRoute& b) {
        return std::tuple(a.duration, a.cost, a.flights.size()) < std::tuple(b.duration, b.cost, b.flights.size());
    });
    truncated = work > budget || out.size() > static_cast<std::size_t>(cap);
    if(out.size() > static_cast<std::size_t>(cap))
        out.resize(at(cap));
    return out;
}

/// A configuration found: the routes, the blocks (flight ids into the flights of the routes)
/// and the way of every segment, plane by plane.
struct Configuration
{
    std::vector<int> routes;
    std::vector<std::vector<int>> blocks;
    std::vector<std::vector<int>> ways; ///< per plane, per segment, the index in its Pareto list
    std::vector<Time> departure;        ///< per flight of the routes
    Cost cost = 0;
    Time makespan = 0;
};

class ThreadSearch
{
public:
    ThreadSearch(const GraphInstance& g, const Table& T, const GraphSolveOptions& options)
        : g_(g)
        , T_(T)
        , options_(options)
        , ways_(paretoWays(T, options.waysPerPair))
    {
        r_ = std::max(g.t - g.p, 0);
        if(r_ > 0)
            routes_ = returnRoutes(T, options.routes, options.threadWork, truncated_);
    }

    void run()
    {
        if(r_ > 0 && routes_.empty())
            return;
        // The sets of r routes, among the first routes (as many as keep them below 300,000 sets),
        // by increasing number of flights, then duration, then cost.
        std::size_t usable = routes_.size();
        const auto sets = [&](std::size_t k) {
            double c = 1;
            for(int i = 0; i < r_; ++i)
                c = c * static_cast<double>(k + at(i)) / static_cast<double>(i + 1);
            return c;
        };
        while(usable > 1 && sets(usable) > 300'000)
            --usable;
        if(usable < routes_.size())
            truncated_ = true;
        std::vector<std::vector<int>> all;
        std::vector<int> pick;
        const std::function<void(int)> gen = [&](int from) {
            if(static_cast<int>(pick.size()) == r_)
            {
                all.push_back(pick);
                return;
            }
            for(int k = from; k < static_cast<int>(usable); ++k)
            {
                pick.push_back(k);
                gen(k);
                pick.pop_back();
            }
        };
        gen(0);
        const auto key = [&](const std::vector<int>& set) {
            std::size_t flights = 0;
            Time duration = 0;
            Cost cost = 0;
            for(int k : set)
            {
                flights += routes_[at(k)].flights.size();
                duration += routes_[at(k)].duration;
                cost += routes_[at(k)].cost;
            }
            return std::tuple(flights, duration, cost);
        };
        std::ranges::stable_sort(all, [&](const auto& a, const auto& b) { return key(a) < key(b); });
        // First pass: each set within its share of the work; then the sets left unfinished.
        setLimit_ = std::max<std::uint64_t>(options_.threadWork / 200, 50'000);
        std::vector<std::size_t> unfinished;
        for(std::size_t i = 0; i < all.size() && !cut_; ++i)
        {
            setWork_ = 0;
            setCut_ = false;
            deal(all[i]);
            if(setCut_)
                unfinished.push_back(i);
        }
        setLimit_ = std::numeric_limits<std::uint64_t>::max();
        for(std::size_t i : unfinished)
        {
            if(cut_)
                break;
            setWork_ = 0;
            setCut_ = false;
            deal(all[i]);
        }
    }

    [[nodiscard]] const std::map<std::pair<Cost, Time>, Configuration>& archive() const { return archive_; }
    [[nodiscard]] bool complete() const { return !cut_ && !truncated_; }
    [[nodiscard]] std::uint64_t work() const { return work_; }
    [[nodiscard]] std::uint64_t timetables() const { return timetables_; }

    /// The plan of a configuration (Theorem 4.2(a) there): every plane flies its ways as soon as
    /// it can and its flights at their departures; one passenger rides every way of a track.
    [[nodiscard]] Plan plan(const Configuration& cfg) const
    {
        const std::vector<RouteFlight> flights = flightsOf(cfg.routes);
        const std::vector<std::pair<int, int>> index = indexOf(cfg.routes);
        const int p = g_.p;
        // Segment s of plane b runs from (s == 0 ? C_I : the destination of flight s - 1)
        // to (s == size ? C_G : the origin of flight s).
        // The way after a flight: (plane, segment).
        std::vector<std::pair<int, int>> after(flights.size());
        for(int b = 0; b < p; ++b)
            for(std::size_t s = 0; s < cfg.blocks[at(b)].size(); ++s)
                after[at(cfg.blocks[at(b)][s])] = {b, static_cast<int>(s) + 1};
        // The first flight of every route, and the next way of a way.
        const auto firstOf = [&](int route) {
            for(std::size_t f = 0; f < flights.size(); ++f)
                if(index[f].first == route && index[f].second == 0)
                    return static_cast<int>(f);
            return -1;
        };
        const auto lastOf = [&](int route) {
            int best = -1;
            for(std::size_t f = 0; f < flights.size(); ++f)
                if(index[f].first == route && (best < 0 || index[f].second > index[at(best)].second))
                    best = static_cast<int>(f);
            return best;
        };
        (void)firstOf;
        std::vector<std::vector<int>> passenger(at(p));
        for(int b = 0; b < p; ++b)
            passenger[at(b)].assign(cfg.blocks[at(b)].size() + 1, -1);
        std::vector<std::pair<int, int>> starts;
        for(int b = 0; b < p; ++b)
            starts.emplace_back(b, 0);
        for(std::size_t k = 0; k < cfg.routes.size(); ++k)
            starts.push_back(after[at(lastOf(static_cast<int>(k)))]);
        for(std::size_t s = 0; s < starts.size() && static_cast<int>(s) < g_.t; ++s)
        {
            auto [b, seg] = starts[s];
            for(int guard = 0; guard < 10'000; ++guard)
            {
                passenger[at(b)][at(seg)] = static_cast<int>(s);
                const auto& block = cfg.blocks[at(b)];
                if(at(seg) == block.size())
                    break; // the last way of the plane ends in C_G
                const int f = block[at(seg)];
                const auto [route, i] = index[at(f)];
                if(i == 0)
                    break; // the way ends at the origin C_G of a route
                // The flight before f on its route, and the way after it.
                int prev = -1;
                for(std::size_t h = 0; h < flights.size(); ++h)
                    if(index[h].first == route && index[h].second == i - 1)
                        prev = static_cast<int>(h);
                std::tie(b, seg) = after[at(prev)];
            }
        }
        Plan plan;
        for(int b = 0; b < p; ++b)
        {
            std::vector<Leg> legs;
            int where = 0;
            Time when = 0;
            const auto& block = cfg.blocks[at(b)];
            const auto fly = [&](const Way& w, int pax) {
                for(int stop : w.stops)
                {
                    const Time d = T_(where, stop);
                    legs.push_back({where, stop, when, when + d, pax});
                    where = stop;
                    when += d;
                }
            };
            for(std::size_t s = 0; s <= block.size(); ++s)
            {
                const int to = s == block.size() ? T_.L - 1 : flights[at(block[s])].from;
                fly(ways_[at(where) * at(T_.L) + at(to)][at(cfg.ways[at(b)][s])], passenger[at(b)][s]);
                if(s == block.size())
                    break;
                const RouteFlight& f = flights[at(block[s])];
                const Time dep = cfg.departure[at(block[s])];
                legs.push_back({f.from, f.to, dep, dep + f.duration, -1});
                where = f.to;
                when = dep + f.duration;
            }
            plan.planes.push_back(std::move(legs));
        }
        return plan;
    }

private:
    [[nodiscard]] std::vector<RouteFlight> flightsOf(const std::vector<int>& routes) const
    {
        std::vector<RouteFlight> out;
        for(int k : routes)
            out.insert(out.end(), routes_[at(k)].flights.begin(), routes_[at(k)].flights.end());
        return out;
    }
    /// Per flight: (position of its route in `routes`, its index on the route).
    [[nodiscard]] std::vector<std::pair<int, int>> indexOf(const std::vector<int>& routes) const
    {
        std::vector<std::pair<int, int>> out;
        for(std::size_t k = 0; k < routes.size(); ++k)
            for(std::size_t i = 0; i < routes_[at(routes[k])].flights.size(); ++i)
                out.emplace_back(static_cast<int>(k), static_cast<int>(i));
        return out;
    }

    bool spend(std::uint64_t units)
    {
        work_ += units;
        setWork_ += units;
        if(work_ > options_.threadWork)
        {
            cut_ = true;
            return false;
        }
        if(setWork_ > setLimit_)
        {
            setCut_ = true;
            return false;
        }
        return true;
    }
    [[nodiscard]] bool stopped() const { return cut_ || setCut_; }

    void deal(const std::vector<int>& routes)
    {
        flights_ = flightsOf(routes);
        index_ = indexOf(routes);
        routesNow_ = routes;
        blocks_.assign(at(g_.p), {});
        placed_.assign(flights_.size(), 0);
        dealFrom(0, 0);
    }

    /// Fill block b; `count` flights are placed.
    void dealFrom(int b, std::size_t count)
    {
        if(stopped() || !spend(1))
            return;
        if(count == flights_.size())
        {
            ways();
            return;
        }
        if(b >= g_.p)
            return;
        auto& block = blocks_[at(b)];
        for(std::size_t f = 0; f < flights_.size(); ++f)
        {
            if(placed_[f])
                continue;
            // Symmetry of the planes: the first flights of the blocks increase.
            if(block.empty() && b > 0 && static_cast<int>(f) < blocks_[at(b - 1)].front())
                continue;
            // Route order inside a block: the earlier flights of the same route that the block
            // holds must be the run of flights just before, i - 1, i - 2, ... (the plane flies
            // them in a row; otherwise no timetable exists when durations are positive).
            const auto [route, i] = index_[f];
            int earlier = 0;
            for(int h : block)
                earlier += index_[at(h)].first == route && index_[at(h)].second < i;
            int run = 0;
            for(std::size_t h = block.size(); h-- > 0;)
            {
                if(index_[at(block[h])].first != route || index_[at(block[h])].second != i - 1 - run)
                    break;
                ++run;
            }
            if(earlier != run)
                continue;
            block.push_back(static_cast<int>(f));
            placed_[f] = 1;
            dealFrom(b, count + 1);
            placed_[f] = 0;
            block.pop_back();
            if(stopped())
                return;
        }
        if(!block.empty())
            dealFrom(b + 1, count);
    }

    /// Every choice of ways for the dealt blocks, then its timetable.
    void ways()
    {
        const int L = T_.L;
        struct Segment
        {
            int plane;
            std::size_t index;
            const std::vector<Way>* options;
        };
        std::vector<Segment> segs;
        for(int b = 0; b < g_.p; ++b)
        {
            const auto& block = blocks_[at(b)];
            int from = 0;
            for(std::size_t s = 0; s <= block.size(); ++s)
            {
                const int to = s == block.size() ? L - 1 : flights_[at(block[s])].from;
                const auto& list = ways_[at(from) * at(L) + at(to)];
                if(list.empty())
                    return;
                segs.push_back({b, s, &list});
                if(s < block.size())
                    from = flights_[at(block[s])].to;
            }
        }
        std::vector<int> choice(segs.size(), 0);
        // The planes without flights are interchangeable: their ways are chosen in order.
        for(std::uint64_t combos = 0; combos < 4096; ++combos)
        {
            bool canonical = true;
            for(std::size_t s = 1; s < segs.size(); ++s)
                if(blocks_[at(segs[s].plane)].empty() && blocks_[at(segs[s - 1].plane)].empty() && choice[s] < choice[s - 1])
                    canonical = false;
            if(canonical && !evaluate(segs, choice))
                return;
            std::size_t s = 0;
            while(s < segs.size() && ++choice[s] >= static_cast<int>(segs[s].options->size()))
                choice[s++] = 0;
            if(s == segs.size())
                return;
        }
    }

    template<class Segments>
    bool evaluate(const Segments& segs, const std::vector<int>& choice)
    {
        const std::size_t F = flights_.size();
        if(!spend(F + 1))
            return false;
        ++timetables_;
        // The ways per plane and segment.
        std::vector<std::vector<int>> wayIndex(at(g_.p));
        std::vector<std::vector<Time>> wayDur(at(g_.p));
        Cost cost = 0;
        for(int k : routesNow_)
            cost += routes_[at(k)].cost;
        for(std::size_t s = 0; s < segs.size(); ++s)
        {
            const Way& w = (*segs[s].options)[at(choice[s])];
            wayIndex[at(segs[s].plane)].push_back(choice[s]);
            wayDur[at(segs[s].plane)].push_back(w.duration);
            cost += w.cost;
        }
        // The earliest timetable: the longest paths of the difference constraints.
        std::vector<Time> dep(F, 0);
        for(int b = 0; b < g_.p; ++b)
            if(!blocks_[at(b)].empty())
                dep[at(blocks_[at(b)].front())] = wayDur[at(b)][0];
        bool changed = true;
        for(std::size_t round = 0; round <= F + 1 && changed; ++round)
        {
            changed = false;
            const auto raise = [&](std::size_t v, Time value) {
                if(value > dep[v])
                {
                    dep[v] = value;
                    changed = true;
                }
            };
            for(int b = 0; b < g_.p; ++b)
            {
                const auto& block = blocks_[at(b)];
                for(std::size_t s = 0; s + 1 < block.size(); ++s)
                    raise(at(block[s + 1]), dep[at(block[s])] + flights_[at(block[s])].duration + wayDur[at(b)][s + 1]);
            }
            for(std::size_t f = 0; f + 1 < F; ++f)
                if(index_[f].first == index_[f + 1].first)
                    raise(f, dep[f + 1] - flights_[f].duration);
            if(round == F + 1 && changed)
                return true; // a positive cycle: no timetable
        }
        if(changed)
            return true;
        Time makespan = 0;
        for(int b = 0; b < g_.p; ++b)
        {
            const auto& block = blocks_[at(b)];
            const Time end = block.empty() ? wayDur[at(b)][0]
                                           : dep[at(block.back())] + flights_[at(block.back())].duration + wayDur[at(b)].back();
            makespan = std::max(makespan, end);
        }
        // The archive keeps the Pareto set.
        for(const auto& [key, cfg] : archive_)
            if(key.first <= cost && key.second <= makespan)
                return true;
        std::erase_if(archive_, [&](const auto& item) { return cost <= item.first.first && makespan <= item.first.second; });
        archive_[{cost, makespan}] = Configuration{routesNow_, blocks_, wayIndex, dep, cost, makespan};
        return true;
    }

    const GraphInstance& g_;
    const Table& T_;
    GraphSolveOptions options_;
    std::vector<std::vector<Way>> ways_;
    std::vector<ReturnRoute> routes_;
    int r_ = 0;
    std::uint64_t work_ = 0, timetables_ = 0;
    bool cut_ = false, setCut_ = false, truncated_ = false;
    std::uint64_t setWork_ = 0, setLimit_ = std::numeric_limits<std::uint64_t>::max();
    // The current set of routes and dealing.
    std::vector<int> routesNow_;
    std::vector<RouteFlight> flights_;
    std::vector<std::pair<int, int>> index_;
    std::vector<std::vector<int>> blocks_;
    std::vector<char> placed_;
    std::map<std::pair<Cost, Time>, Configuration> archive_;
};

// ---------------------------------------------------------------------------
// The metric closure
// ---------------------------------------------------------------------------

/// Why the metric closure is not an instance of the clique solver, or nothing.
std::optional<std::string> closureObstacle(const GraphInstance& g, const Table& T)
{
    const int L = T.L;
    if(g.n < 1)
        return "the graph has no city";
    if(g.p > g.t)
        return "more planes than passengers";
    if(T(0, L - 1) >= 0 || T(L - 1, 0) >= 0)
        return "a flight joins the hubs";
    for(int a = 0; a < L; ++a)
        for(int b = 0; b < L; ++b)
            if(a != b && T(a, b) != T(b, a))
                return "a flight is one-way or lasts differently in the two directions";
    return std::nullopt;
}

/// Shortest durations (then least landing costs) between all pairs, with the next location.
struct Closure
{
    std::vector<Time> dist;
    std::vector<Cost> cost;
    std::vector<int> next;
};

Closure shortestPaths(const Table& T)
{
    const int L = T.L;
    constexpr Time inf = std::numeric_limits<Time>::max() / 4;
    Closure c{std::vector<Time>(at(L) * at(L), inf), std::vector<Cost>(at(L) * at(L), 0), std::vector<int>(at(L) * at(L), -1)};
    const auto ix = [&](int a, int b) { return at(a) * at(L) + at(b); };
    for(int a = 0; a < L; ++a)
    {
        c.dist[ix(a, a)] = 0;
        c.next[ix(a, a)] = a;
        for(int b = 0; b < L; ++b)
            if(a != b && T(a, b) >= 0 && std::pair(T(a, b), T.land[at(b)]) < std::pair(c.dist[ix(a, b)], c.cost[ix(a, b)]))
            {
                c.dist[ix(a, b)] = T(a, b);
                c.cost[ix(a, b)] = T.land[at(b)];
                c.next[ix(a, b)] = b;
            }
    }
    for(int k = 0; k < L; ++k)
        for(int a = 0; a < L; ++a)
            for(int b = 0; b < L; ++b)
            {
                if(c.dist[ix(a, k)] >= inf || c.dist[ix(k, b)] >= inf)
                    continue;
                const std::pair cand(c.dist[ix(a, k)] + c.dist[ix(k, b)], c.cost[ix(a, k)] + c.cost[ix(k, b)]);
                if(cand < std::pair(c.dist[ix(a, b)], c.cost[ix(a, b)]))
                {
                    c.dist[ix(a, b)] = cand.first;
                    c.cost[ix(a, b)] = cand.second;
                    c.next[ix(a, b)] = c.next[ix(a, k)];
                }
            }
    return c;
}

// ---------------------------------------------------------------------------
// The linear program of the prices on the graph, with a box of landings
// ---------------------------------------------------------------------------

using detail::lp::Arc;
using detail::lp::Basis;
using detail::lp::kInf;

/// The cheapest walk without time (Bellman-Ford from C_I): its weight and its flight counts, or a
/// cycle of negative weight among the locations it reaches (`cycle` true; its counts).
double staticWalk(const std::vector<Arc>& arcs, int L, const std::vector<double>& w, std::vector<int>& count, bool& cycle)
{
    std::vector<double> V(at(L), kInf);
    std::vector<int> pred(at(L), -1);
    V[0] = 0;
    int last = -1;
    for(int round = 0; round <= L; ++round)
    {
        last = -1;
        for(std::size_t k = 0; k < arcs.size(); ++k)
            if(V[at(arcs[k].from)] < kInf && V[at(arcs[k].from)] + w[k] < V[at(arcs[k].to)] - 1e-12)
            {
                V[at(arcs[k].to)] = V[at(arcs[k].from)] + w[k];
                pred[at(arcs[k].to)] = static_cast<int>(k);
                last = arcs[k].to;
            }
        if(last < 0)
            break;
    }
    std::ranges::fill(count, 0);
    cycle = last >= 0;
    if(cycle)
    {
        // Walk back L steps to land on the cycle, then collect it.
        int x = last;
        for(int i = 0; i < L; ++i)
            x = arcs[at(pred[at(x)])].from;
        const int start = x;
        do
        {
            const int k = pred[at(x)];
            ++count[at(k)];
            x = arcs[at(k)].from;
        } while(x != start);
        return -kInf;
    }
    if(V[at(L - 1)] == kInf)
        return kInf;
    int x = L - 1;
    for(int hops = 0; x != 0 && hops <= L; ++hops)
    {
        const int k = pred[at(x)];
        ++count[at(k)];
        x = arcs[at(k)].from;
    }
    return V[at(L - 1)];
}

struct ProgramOutcome
{
    std::optional<SplitTree> leaf; ///< a verified leaf that reaches the target
    Cost best = 0;                  ///< the best bound verified (0 if none)
    SplitTree bestLeaf;            ///< its leaf
    std::optional<double> optimum;  ///< the optimum, when the program ended
    std::vector<double> landings;   ///< per city, in the optimal fractional plan
    std::vector<double> flights;    ///< per flight of the instance (in its order), in that plan
    bool finished = false;          ///< solved to its optimum
    std::uint64_t work = 0;
};

class GraphProgram
{
public:
    GraphProgram(const GraphInstance& g, const GraphSolveOptions& options)
        : g_(g)
        , options_(options)
    {
        for(const GraphFlight& f : g.flights)
            gcd_ = std::gcd(gcd_, f.duration);
        if(gcd_ == 0)
            gcd_ = 1;
    }

    /// The program at `level` (nothing: without time), with landing costs (`costs`) or none, in
    /// the box, for the target: with costs a bound >= target; without, the fastest-point test.
    ProgramOutcome solve(std::optional<Time> level, bool costs, Cost target, const std::vector<LandingRange>& box,
                         const std::vector<LandingRange>& fbox)
    {
        ProgramOutcome out;
        const int n = g_.n, L = n + 2;
        const auto landOf = [&](int x) { return costs && x >= 1 && x <= n ? static_cast<double>(g_.c[at(x - 1)]) : 0.0; };
        std::vector<Arc> arcs;
        for(const GraphFlight& f : g_.flights)
        {
            const double land = landOf(f.to);
            arcs.push_back({f.from, f.to, f.duration / gcd_, land, f.duration == 0 ? land : kInf});
        }
        const std::size_t A = arcs.size();
        if(level && (static_cast<std::uint64_t>(*level) + 1) * std::max<std::size_t>(A, 1) > options_.programSize)
            return out;
        // Rows: planes, passengers, flights, then the box: a row per end of a range.
        struct BoxRow
        {
            int city; ///< a row of the landings in a city, or -1
            int arc;  ///< a row of the number of flights of an arc, or -1
            bool upper;
            std::int64_t bound;
        };
        std::vector<BoxRow> boxRows;
        for(int x = 0; x < n; ++x)
        {
            if(box[at(x)].lo > 0)
                boxRows.push_back({x, -1, false, box[at(x)].lo});
            if(box[at(x)].hi >= 0)
                boxRows.push_back({x, -1, true, box[at(x)].hi});
        }
        const auto frange = [&](std::size_t k) -> const LandingRange& { return fbox[at(arcs[k].from) * at(L) + at(arcs[k].to)]; };
        for(std::size_t k = 0; k < A; ++k)
        {
            if(frange(k).lo > 0)
                boxRows.push_back({-1, static_cast<int>(k), false, frange(k).lo});
            if(frange(k).hi >= 0)
                boxRows.push_back({-1, static_cast<int>(k), true, frange(k).hi});
        }
        const auto rowValue = [&](std::size_t r, const std::vector<int>& cnt, const std::vector<double>& lands) {
            return boxRows[r].city >= 0 ? lands[at(boxRows[r].city)] : static_cast<double>(cnt[at(boxRows[r].arc)]);
        };
        const std::size_t kPlanes = 0, kPass = 1, kFlights = 2, kBox = 2 + A, m = 2 + A + boxRows.size();
        detail::lp::Oracles oracles(arcs, L, level ? *level / gcd_ : 0);
        const std::uint64_t perPivot = 2 * static_cast<std::uint64_t>(m) * m, perFactor = static_cast<std::uint64_t>(m) * m * m;
        const std::uint64_t perOracle = level ? oracles.work() : static_cast<std::uint64_t>(L + 1) * A;
        std::vector<int> count(A), use(A);
        const auto landingsOf = [&](const std::vector<int>& cnt) {
            std::vector<double> l(at(n), 0.0);
            for(std::size_t k = 0; k < A; ++k)
                if(arcs[k].to >= 1 && arcs[k].to <= n)
                    l[at(arcs[k].to - 1)] += cnt[k];
            return l;
        };
        bool cycle = false;
        const auto walk = [&](const std::vector<double>& w) {
            out.work += perOracle;
            if(level)
            {
                cycle = false;
                return oracles.walk(w, count);
            }
            return staticWalk(arcs, L, w, count, cycle);
        };
        const double goal = costs ? static_cast<double>(target) - 1.0 : 0.0;
        const auto verify = [&](const std::vector<double>& mu, const std::vector<double>& ch, const std::vector<double>& fch, std::int64_t q) {
            SplitTree leaf;
            leaf.q = q;
            for(int x = 0; x < n; ++x)
                if(const double v = std::round(static_cast<double>(q) * ch[at(x)]); v != 0 && std::abs(v) < 1e12)
                    leaf.charges.emplace_back(x, static_cast<std::int64_t>(v));
            for(std::size_t k = 0; k < A; ++k)
                if(const double v = std::round(static_cast<double>(q) * fch[k]); v != 0 && std::abs(v) < 1e12)
                    leaf.fcharges.push_back({arcs[k].from, arcs[k].to, static_cast<std::int64_t>(v)});
            leaf.flight = !leaf.fcharges.empty();
            for(std::size_t k = 0; k < A; ++k)
            {
                double v = std::round(static_cast<double>(q) * mu[k]);
                if(arcs[k].duration == 0)
                    v = std::min(v, static_cast<double>(q) * arcs[k].land);
                if(v >= 1 && v < 1e12)
                    leaf.prices.push_back({arcs[k].from, arcs[k].to, static_cast<std::int64_t>(v)});
            }
            const GraphTreeBound b = graphTreeBound(g_, level, leaf, costs, &box, &fbox);
            out.work += perOracle * 2;
            if(b.failed == 0 && (b.bound > out.best || (out.best == 0 && out.bestLeaf.prices.empty())))
            {
                out.best = b.bound;
                out.bestLeaf = leaf;
            }
            if(b.failed == 0 && b.bound >= target)
            {
                out.leaf = leaf;
                return true;
            }
            return false;
        };
        const auto consider = [&](const std::vector<double>& mu, const std::vector<double>& ch, const std::vector<double>& fch) {
            for(std::int64_t q = 1; q <= 1000; ++q)
            {
                bool whole = true;
                for(std::size_t k = 0; k < A && whole; ++k)
                    whole = std::abs(q * mu[k] - std::round(q * mu[k])) <= 1e-6;
                for(int x = 0; x < n && whole; ++x)
                    whole = std::abs(q * ch[at(x)] - std::round(q * ch[at(x)])) <= 1e-6;
                for(std::size_t k = 0; k < A && whole; ++k)
                    whole = std::abs(q * fch[k] - std::round(q * fch[k])) <= 1e-6;
                if(whole)
                {
                    if(verify(mu, ch, fch, q))
                        return true;
                    break;
                }
            }
            for(std::int64_t q : {1, 2, 3, 4, 6, 8, 12, 24, 60})
                if(verify(mu, ch, fch, q))
                    return true;
            return false;
        };

        // A first walk.
        std::vector<double> w(A), mu(A, 0.0), ch(at(n), 0.0), fch(A, 0.0);
        for(std::size_t k = 0; k < A; ++k)
            w[k] = arcs[k].land;
        const double V0 = walk(w);
        if(V0 == kInf)
        {
            // No walk reaches C_G: the bound of a leaf without prices is infinite.
            verify(mu, ch, fch, 1);
            out.finished = true;
            return out;
        }
        if(cycle)
            return out; // a negative cycle with non-negative weights cannot happen
        const double left0 = costs ? 2.0 * (static_cast<double>(target) + 1.0) : 0.0;
        double left = left0;
        const double big = costs ? 2.0 * (static_cast<double>(target) + 1.0) * std::max(1, g_.p + g_.t) : 1.0 * (g_.p + g_.t + 1);
        const double routeCost = costs ? 0.0 : -1.0;
        std::vector<double> rhs(m, 0.0);
        rhs[kPlanes] = g_.p;
        rhs[kPass] = g_.t;
        std::uint64_t state = 0x9E3779B97F4A7C15ULL;
        for(std::size_t k = 0; k < A; ++k)
        {
            state = state * 6364136223846793005ULL + 1442695040888963407ULL;
            rhs[kFlights + k] = -1e-6 * (1.0 + static_cast<double>(state >> 11) / 9007199254740992.0);
        }
        for(std::size_t r = 0; r < boxRows.size(); ++r)
            rhs[kBox + r] = static_cast<double>(boxRows[r].bound);
        Basis B(m, rhs);
        std::vector<double> column(m, 0.0);
        const std::vector<double> l0 = landingsOf(count);
        column[kPlanes] = 1.0;
        for(std::size_t k = 0; k < A; ++k)
            column[kFlights + k] = count[k];
        for(std::size_t r = 0; r < boxRows.size(); ++r)
            column[kBox + r] = rowValue(r, count, l0);
        double walkCost0 = 0;
        for(std::size_t k = 0; k < A; ++k)
            walkCost0 += arcs[k].land * count[k];
        B.set(kPlanes, column, walkCost0, Basis::Kind::Walk);
        std::ranges::fill(column, 0.0);
        column[kPass] = 1.0;
        B.set(kPass, column, left, Basis::Kind::LeftBehind);
        for(std::size_t k = 0; k < A; ++k)
        {
            std::ranges::fill(column, 0.0);
            column[kFlights + k] = -1.0;
            B.set(kFlights + k, column, 0.0, Basis::Kind::Slack);
        }
        // A box row: the slack if the first walk satisfies it, the artificial column otherwise.
        const auto boxColumn = [&](std::size_t r, bool slack) {
            std::ranges::fill(column, 0.0);
            const double sign = boxRows[r].upper ? 1.0 : -1.0;
            column[kBox + r] = slack ? sign : -sign;
            return slack ? 0.0 : big;
        };
        for(std::size_t r = 0; r < boxRows.size(); ++r)
        {
            const double used = g_.p * rowValue(r, count, l0);
            const bool slackFits = boxRows[r].upper ? used <= static_cast<double>(boxRows[r].bound) : used >= static_cast<double>(boxRows[r].bound);
            const double cost = boxColumn(r, slackFits);
            B.set(kBox + r, column, cost, slackFits ? Basis::Kind::BoxSlack : Basis::Kind::Artificial);
        }
        out.work += perFactor;
        if(!B.factor())
            return out;
        std::vector<double> y(m), u(m), lastTried;
        B.duals(y);
        int since = 0, raised = 0;
        const auto refactor = [&]() {
            out.work += perFactor;
            since = 0;
            if(!B.factor())
                return false;
            B.duals(y);
            return true;
        };
        while(true)
        {
            if(out.work > options_.programWork)
                return out;
            double reduced = -detail::lp::kBox;
            Basis::Kind kind = Basis::Kind::Slack;
            std::size_t which = SIZE_MAX;
            for(std::size_t k = 0; k < A; ++k)
            {
                if(y[kFlights + k] < reduced)
                {
                    reduced = y[kFlights + k];
                    kind = Basis::Kind::Slack;
                    which = k;
                }
                if(arcs[k].cap != kInf && arcs[k].cap - y[kFlights + k] < reduced)
                {
                    reduced = arcs[k].cap - y[kFlights + k];
                    kind = Basis::Kind::Relief;
                    which = k;
                }
            }
            for(std::size_t r = 0; r < boxRows.size(); ++r)
            {
                // The slack of an upper row (+1) prices -y, of a lower row (-1) +y.
                const double slackReduced = boxRows[r].upper ? -y[kBox + r] : y[kBox + r];
                if(slackReduced < reduced)
                {
                    reduced = slackReduced;
                    kind = Basis::Kind::BoxSlack;
                    which = A + r;
                }
                const double artReduced = big + (boxRows[r].upper ? y[kBox + r] : -y[kBox + r]);
                if(artReduced < reduced)
                {
                    reduced = artReduced;
                    kind = Basis::Kind::Artificial;
                    which = A + r;
                }
            }
            double cost = 0;
            std::ranges::fill(column, 0.0);
            if(which != SIZE_MAX)
            {
                if(which < A)
                {
                    column[kFlights + which] = kind == Basis::Kind::Slack ? -1.0 : 1.0;
                    cost = kind == Basis::Kind::Slack ? 0.0 : arcs[which].cap;
                }
                else
                    cost = boxColumn(which - A, kind == Basis::Kind::BoxSlack);
            }
            else
            {
                for(std::size_t k = 0; k < A; ++k)
                    mu[k] = std::clamp(y[kFlights + k], 0.0, arcs[k].cap);
                std::ranges::fill(ch, 0.0);
                std::ranges::fill(fch, 0.0);
                for(std::size_t r = 0; r < boxRows.size(); ++r)
                {
                    const double charge = -(boxRows[r].upper ? std::min(y[kBox + r], 0.0) : std::max(y[kBox + r], 0.0));
                    if(boxRows[r].city >= 0)
                        ch[at(boxRows[r].city)] += charge;
                    else
                        fch[at(boxRows[r].arc)] += charge;
                }
                for(std::size_t k = 0; k < A; ++k)
                    w[k] = arcs[k].land - mu[k] + (arcs[k].to >= 1 && arcs[k].to <= n ? ch[at(arcs[k].to - 1)] : 0.0) + fch[k];
                const double V = walk(w);
                std::vector<int> walkCount = count;
                const double rho = oracles.route(mu, use);
                out.work += perOracle;
                double correction = 0;
                for(int x = 0; x < n; ++x)
                    correction += ch[at(x)] * static_cast<double>(ch[at(x)] >= 0 ? std::max<std::int64_t>(box[at(x)].hi, 0) : box[at(x)].lo);
                for(std::size_t k = 0; k < A; ++k)
                    correction += fch[k] * static_cast<double>(fch[k] >= 0 ? std::max<std::int64_t>(frange(k).hi, 0) : frange(k).lo);
                const double value = cycle ? -kInf : g_.p * V + g_.t * rho - correction;
                if(!cycle && value > goal + detail::lp::kReduced && (mu != lastTried))
                {
                    lastTried = mu;
                    if(consider(mu, ch, fch))
                        return out;
                }
                const std::vector<double> lw = landingsOf(walkCount);
                double walkCost = 0, walkReduced = cycle ? 0.0 : -y[kPlanes], routeReduced = routeCost - y[kPass];
                for(std::size_t k = 0; k < A; ++k)
                {
                    walkCost += arcs[k].land * walkCount[k];
                    walkReduced -= y[kFlights + k] * walkCount[k];
                    routeReduced += y[kFlights + k] * use[k];
                }
                for(std::size_t r = 0; r < boxRows.size(); ++r)
                    walkReduced -= y[kBox + r] * rowValue(r, walkCount, lw);
                walkReduced += walkCost;
                const double leftReduced = left - y[kPass];
                reduced = -detail::lp::kReduced;
                bool found = false;
                if(walkReduced < reduced)
                {
                    reduced = walkReduced;
                    kind = cycle ? Basis::Kind::Cycle : Basis::Kind::Walk;
                    found = true;
                }
                if(routeReduced < reduced)
                {
                    reduced = routeReduced;
                    kind = Basis::Kind::Route;
                    found = true;
                }
                if(leftReduced < reduced)
                {
                    reduced = leftReduced;
                    kind = Basis::Kind::LeftBehind;
                    found = true;
                }
                if(!found)
                {
                    if(since > 0)
                    {
                        if(!refactor())
                            return out;
                        continue;
                    }
                    if(costs && B.valueOf(Basis::Kind::LeftBehind) > 1e-5 && raised < 16)
                    {
                        left *= 4.0;
                        ++raised;
                        B.setCost(Basis::Kind::LeftBehind, left);
                        B.duals(y);
                        continue;
                    }
                    out.finished = true;
                    out.optimum = cycle ? std::optional<double>() : std::optional<double>(value);
                    out.landings.assign(at(n), 0.0);
                    out.flights.assign(A, 0.0);
                    for(std::size_t i = 0; i < m; ++i)
                        if(B.kindAt(i) == Basis::Kind::Walk || B.kindAt(i) == Basis::Kind::Cycle)
                        {
                            const double* col = B.columnAt(i);
                            for(std::size_t k = 0; k < A; ++k)
                            {
                                out.flights[k] += B.valueAt(i) * col[kFlights + k];
                                if(arcs[k].to >= 1 && arcs[k].to <= n)
                                    out.landings[at(arcs[k].to - 1)] += B.valueAt(i) * col[kFlights + k];
                            }
                        }
                    if(!out.leaf && !cycle)
                        consider(mu, ch, fch);
                    return out;
                }
                if(kind == Basis::Kind::Walk || kind == Basis::Kind::Cycle)
                {
                    column[kPlanes] = kind == Basis::Kind::Walk ? 1.0 : 0.0;
                    for(std::size_t k = 0; k < A; ++k)
                        column[kFlights + k] = walkCount[k];
                    for(std::size_t r = 0; r < boxRows.size(); ++r)
                        column[kBox + r] = rowValue(r, walkCount, lw);
                    cost = walkCost;
                }
                else if(kind == Basis::Kind::Route)
                {
                    column[kPass] = 1.0;
                    for(std::size_t k = 0; k < A; ++k)
                        column[kFlights + k] = -use[k];
                    cost = routeCost;
                }
                else
                {
                    column[kPass] = 1.0;
                    cost = left;
                }
            }
            out.work += perPivot;
            if(!B.enter(column, cost, kind, reduced, y, u))
                return out;
            if(++since >= detail::lp::kRefactor && !refactor())
                return out;
        }
    }

private:
    const GraphInstance& g_;
    GraphSolveOptions options_;
    Time gcd_ = 0;
};

/// The search of a tree of case splits that reaches the target, from the box.
struct SplitSearch
{
    GraphProgram& program;
    const GraphSolveOptions& options;
    std::optional<Time> level;
    bool costs;
    Cost target;
    int nodes = 0;
    GraphBound* report = nullptr;

    const GraphInstance& graph;
    std::vector<LandingRange> fbox; ///< the box on the flights, by from * (n + 2) + to

    std::optional<SplitTree> build(std::vector<LandingRange>& box, int depth)
    {
        if(nodes >= options.splitNodes)
        {
            report->why = "the search of a tree stopped at " + std::to_string(options.splitNodes) + " programs";
            return std::nullopt;
        }
        ++nodes;
        ++report->programs;
        ProgramOutcome o = program.solve(level, costs, target, box, fbox);
        if(depth == 0)
        {
            report->verified = o.best;
            report->optimum = o.optimum;
        }
        if(o.leaf)
            return o.leaf;
        if(!o.finished)
        {
            report->why = "the linear program of the prices did not finish within its work limit";
            return std::nullopt;
        }
        if(!o.optimum)
        {
            report->why = "the linear program of the prices ended without a value";
            return std::nullopt;
        }
        if(*o.optimum > (costs ? static_cast<double>(target) - 1.0 : 0.0) + 1e-6)
        {
            report->why = "the prices of the linear program reach the target, but no denominator rounds them to prices that verify";
            return std::nullopt;
        }
        if(depth >= options.splitDepth)
        {
            report->why = "the search of a tree reached its depth limit";
            return std::nullopt;
        }
        // The city whose landings are the furthest from a whole number.
        int city = -1;
        double best = 1e-6;
        for(std::size_t x = 0; x < o.landings.size(); ++x)
        {
            const double frac = o.landings[x] - std::floor(o.landings[x]);
            const double dist = std::min(frac, 1.0 - frac);
            if(dist > best)
            {
                best = dist;
                city = static_cast<int>(x);
            }
        }
        if(city >= 0)
        {
            const auto k = static_cast<std::int64_t>(std::floor(o.landings[at(city)]));
            SplitTree node;
            node.leaf = false;
            node.city = city;
            node.k = k;
            const LandingRange saved = box[at(city)];
            box[at(city)].hi = saved.hi < 0 ? k : std::min(saved.hi, k);
            auto low = build(box, depth + 1);
            box[at(city)] = {std::max(saved.lo, k + 1), saved.hi};
            std::optional<SplitTree> high;
            if(low)
                high = build(box, depth + 1);
            box[at(city)] = saved;
            if(!low || !high)
                return std::nullopt;
            node.children = {std::move(*low), std::move(*high)};
            return node;
        }
        // Every number of landings is whole: split on a flight whose number is not (Theorem 8.20).
        int arc = -1;
        best = 1e-6;
        for(std::size_t k = 0; k < o.flights.size(); ++k)
        {
            const double frac = o.flights[k] - std::floor(o.flights[k]);
            const double dist = std::min(frac, 1.0 - frac);
            if(dist > best)
            {
                best = dist;
                arc = static_cast<int>(k);
            }
        }
        if(arc < 0)
        {
            report->why = "the fractional plan of the linear program has whole numbers of landings in every city and of flights on every flight, and its bound is below the target";
            return std::nullopt;
        }
        const GraphFlight& f = graph.flights[at(arc)];
        const std::size_t cell = at(f.from) * at(graph.n + 2) + at(f.to);
        const auto k = static_cast<std::int64_t>(std::floor(o.flights[at(arc)]));
        SplitTree node;
        node.leaf = false;
        node.flight = true;
        node.from = f.from;
        node.to = f.to;
        node.k = k;
        const LandingRange saved = fbox[cell];
        fbox[cell].hi = saved.hi < 0 ? k : std::min(saved.hi, k);
        auto low = build(box, depth + 1);
        fbox[cell] = {std::max(saved.lo, k + 1), saved.hi};
        std::optional<SplitTree> high;
        if(low)
            high = build(box, depth + 1);
        fbox[cell] = saved;
        if(!low || !high)
            return std::nullopt;
        node.children = {std::move(*low), std::move(*high)};
        return node;
    }
};

GraphBound searchBound(GraphProgram& program, const GraphInstance& g, const GraphSolveOptions& options, std::optional<Time> level, bool costs, Cost target)
{
    GraphBound report;
    if(target <= 0)
    {
        report.tree = SplitTree{};
        return report;
    }
    SplitSearch search{program, options, level, costs, target, 0, &report, g, std::vector<LandingRange>(at(g.n + 2) * at(g.n + 2))};
    std::vector<LandingRange> box(at(g.n));
    report.tree = search.build(box, 0);
    if(report.tree)
    {
        report.why.clear();
        report.verified = graphTreeBound(g, level, *report.tree, costs).bound;
    }
    return report;
}
} // namespace

GraphSolveResult solveGraph(const GraphInstance& g, const GraphSolveOptions& options)
{
    const auto start = std::chrono::steady_clock::now();
    if(const auto why = g.invalid())
        throw std::invalid_argument("graph: " + *why);
    GraphSolveResult result;
    const Table T(g);
    // The points found, with their plans; the archive keeps the Pareto set.
    std::map<std::pair<Cost, Time>, std::pair<Plan, char>> found;
    const auto offer = [&](const Plan& plan, char closure) {
        const PlanCheck sim = checkGraphPlan(g, plan);
        if(!sim.ok)
        {
            ++result.rejected;
            return;
        }
        for(const auto& [key, value] : found)
            if(key.first <= sim.cost && key.second <= sim.makespan)
                return;
        std::erase_if(found, [&](const auto& item) { return sim.cost <= item.first.first && sim.makespan <= item.first.second; });
        found[{sim.cost, sim.makespan}] = {plan, closure};
    };

    if(options.threads)
    {
        ThreadSearch search(g, T, options);
        search.run();
        result.threadSearched = true;
        result.threadComplete = search.complete();
        result.threadWork = search.work();
        result.configurations = search.timetables();
        for(const auto& [key, cfg] : search.archive())
        {
            const Plan plan = search.plan(cfg);
            const PlanCheck sim = checkGraphPlan(g, plan);
            if(!sim.ok || sim.cost != key.first || sim.makespan != key.second)
            {
                ++result.rejected;
                continue;
            }
            offer(plan, 0);
        }
    }
    if(options.closure)
    {
        if(const auto why = closureObstacle(g, T))
            result.closureWhy = *why;
        else
        {
            const Closure c = shortestPaths(T);
            const int L = T.L, n = g.n;
            const auto ix = [&](int a, int b) { return at(a) * at(L) + at(b); };
            constexpr Time inf = std::numeric_limits<Time>::max() / 4;
            bool connected = true;
            for(int a = 0; a < L; ++a)
                for(int b = 0; b < L; ++b)
                    connected = connected && c.dist[ix(a, b)] < inf;
            if(!connected)
                result.closureWhy = "the graph is not connected";
            else
            {
                Instance in;
                in.t = g.t;
                in.p = g.p;
                in.c = g.c;
                FlightTable table(at(n), std::vector<Time>(at(n), 0));
                for(int i = 0; i < n; ++i)
                {
                    in.d.push_back(c.dist[ix(0, i + 1)]);
                    in.dbar.push_back(c.dist[ix(L - 1, i + 1)]);
                    for(int j = 0; j < n; ++j)
                        table[at(i)][at(j)] = i == j ? 0 : c.dist[ix(i + 1, j + 1)];
                }
                in.central = table;
                SolveOptions so;
                so.plans = true;
                so.threads = 1;
                so.refineSeconds = options.closureSeconds;
                std::vector<Plan> plans;
                try
                {
                    if(in.symmetric())
                        plans = solveFront(in, so).plans;
                    else
                        plans = solveBracket(in, so).plans;
                    result.closureUsed = true;
                }
                catch(const std::exception& e)
                {
                    result.closureWhy = std::string("the clique solver failed on the closure: ") + e.what();
                }
                // Unfold every leg along its shortest path.
                for(const Plan& clique : plans)
                {
                    Plan plan;
                    for(const auto& legs : clique.planes)
                    {
                        std::vector<Leg> out;
                        for(const Leg& leg : legs)
                        {
                            int x = leg.from;
                            Time when = leg.depart;
                            for(int guard = 0; x != leg.to && guard <= L; ++guard)
                            {
                                const int y = c.next[ix(x, leg.to)];
                                out.push_back({x, y, when, when + T(x, y), leg.passenger});
                                when += T(x, y);
                                x = y;
                            }
                        }
                        plan.planes.push_back(std::move(out));
                    }
                    offer(plan, 1);
                }
            }
        }
    }
    for(auto& [key, value] : found)
    {
        result.front.push_back({key.first, key.second});
        result.plans.push_back(std::move(value.first));
        result.fromClosure.push_back(value.second);
    }
    // By increasing makespan.
    std::vector<std::size_t> order(result.front.size());
    std::iota(order.begin(), order.end(), 0);
    std::ranges::sort(order, [&](std::size_t a, std::size_t b) { return result.front[a].makespan < result.front[b].makespan; });
    {
        Front f;
        std::vector<Plan> p;
        std::vector<char> c;
        for(std::size_t i : order)
        {
            f.push_back(result.front[i]);
            p.push_back(std::move(result.plans[i]));
            c.push_back(result.fromClosure[i]);
        }
        result.front = std::move(f);
        result.plans = std::move(p);
        result.fromClosure = std::move(c);
    }
    if(result.front.empty())
    {
        result.seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
        return result;
    }

    // The bounds.
    GraphProgram program(g, options);
    const Front& F = result.front;
    if(F.front().makespan > 0)
        result.fastest = searchBound(program, g, options, F.front().makespan - 1, false, 1);
    else
        result.fastest.tree = SplitTree{};
    for(std::size_t i = 0; i + 1 < F.size(); ++i)
        result.gaps.push_back(searchBound(program, g, options, F[i + 1].makespan - 1, true, F[i].cost));
    result.floor = searchBound(program, g, options, std::nullopt, true, F.back().cost);

    bool all = result.fastest.tree && result.floor.tree;
    for(const GraphBound& b : result.gaps)
        all = all && b.tree;
    if(all)
    {
        GraphCertificate cert;
        cert.instance = g;
        cert.front = F;
        cert.plans = result.plans;
        cert.fastest = *result.fastest.tree;
        for(const GraphBound& b : result.gaps)
            cert.gaps.push_back(*b.tree);
        cert.floor = *result.floor.tree;
        const GraphCertificateCheck check = checkGraphCertificate(cert);
        if(check.ok)
        {
            result.exact = true;
            result.certificate = std::move(cert);
        }
        else
            result.floor.why = "the certificate was rejected by the checker: " + check.errors.front();
    }
    result.seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    return result;
}
} // namespace zeno
