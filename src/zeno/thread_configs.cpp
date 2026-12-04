#include <zeno/thread_configs.hpp>

#include <zeno/flights.hpp>

#include <algorithm>
#include <limits>
#include <map>
#include <optional>
#include <stdexcept>
#include <tuple>
#include <utility>

namespace zeno
{
namespace
{
std::size_t at(int v) { return static_cast<std::size_t>(v); }

constexpr Time kNoTime = std::numeric_limits<Time>::min();
constexpr Time kFar = std::numeric_limits<Time>::max() / 4;

/// A flight of a return route. Locations here: the cities 0..n-1, then C_I = n
/// and C_G = n + 1.
struct Flight
{
    int from = 0, to = 0;
    Time length = 0;
};

/// A thread configuration.
struct Config
{
    std::vector<std::vector<int>> routes; ///< the cities of every return route
    /// The blocks: flights by their number, the flights of route 0 first
    /// (from C_G on), then those of route 1, and so on.
    std::vector<std::vector<int>> blocks;
    std::vector<int> connections; ///< the cities of the connections, block after block, in the order flown
    int plain = -1;               ///< city of the planes without block, -1 if every plane has one
};

struct Edge
{
    int from = 0, to = 0;
    Time weight = 0;
};

/// The flights of the routes of a configuration, in the order of Config::blocks.
std::vector<Flight> flightsOf(const Instance& in, const std::vector<std::vector<int>>& routes)
{
    const int n = in.n();
    std::vector<Flight> out;
    for(const auto& route : routes)
    {
        int here = n + 1;
        for(int y : route)
        {
            out.push_back({here, y, here == n + 1 ? in.dbar[at(y)] : in.centralFlight(here, y)});
            here = y;
        }
        out.push_back({here, n, in.d[at(here)]});
    }
    return out;
}

/// The timetable of blocks whose connections have the weights `connections`
/// (block after block, in the order flown): the earliest departure of every
/// flight and the latest arrival of a plane with a block, or nothing if there
/// is no timetable (a positive cycle). `thread` are the edges of the routes:
/// flight i + 1 leaves no later than flight i arrives. A longest path from a
/// source (Bellman-Ford).
std::optional<Time> timetable(const Instance& in, const std::vector<Flight>& flights, const std::vector<Edge>& thread,
                              const std::vector<std::vector<int>>& blocks, const std::vector<Time>& connections, std::vector<Edge>& edges,
                              std::vector<Time>& depart)
{
    const int n = in.n(), CI = n, CG = n + 1;
    const int count = static_cast<int>(flights.size());
    const int source = count, sink = count + 1;
    edges = thread;
    std::size_t next = 0;
    for(const auto& block : blocks)
    {
        int here = CI, prev = -1;
        for(int i : block)
        {
            const Flight& f = flights[at(i)];
            Time move = 0;
            if(here == f.from)
                move = 0;
            else if(here == CI && f.from == CG)
                move = connections[next++];
            else if(here == CI)
                move = in.d[at(f.from)];
            else if(f.from == CG)
                move = in.dbar[at(here)];
            else
                move = in.centralFlight(here, f.from);
            if(prev < 0)
                edges.push_back({source, i, move});
            else
                edges.push_back({prev, i, flights[at(prev)].length + move});
            here = f.to;
            prev = i;
        }
        const Time move = here == CI ? connections[next++] : in.dbar[at(here)];
        edges.push_back({prev, sink, flights[at(prev)].length + move});
    }
    depart.assign(at(count + 2), kNoTime);
    depart[at(source)] = 0;
    for(int round = 0; round < count + 3; ++round)
    {
        bool changed = false;
        for(const Edge& e : edges)
            if(depart[at(e.from)] != kNoTime && depart[at(e.from)] + e.weight > depart[at(e.to)])
            {
                depart[at(e.to)] = depart[at(e.from)] + e.weight;
                changed = true;
            }
        if(!changed)
        {
            const Time latest = depart[at(sink)];
            depart.resize(at(count));
            return latest;
        }
    }
    return std::nullopt;
}

std::vector<Edge> threadEdges(const std::vector<Flight>& flights, int CI)
{
    std::vector<Edge> out;
    for(std::size_t i = 0; i + 1 < flights.size(); ++i)
        if(flights[i].to != CI) // flight i + 1 is the next one of the same route
            out.push_back({static_cast<int>(i) + 1, static_cast<int>(i), -flights[i].length});
    return out;
}

/// The plan of a configuration, with its earliest timetable. The flights of
/// the routes are empty; every other leg carries a passenger. A plane's legs
/// between two of its flights (or before its first, or after its last) form a
/// way, flown as soon as the plane can. The way that ends where flight i + 1
/// of a route leaves hands its passenger to the way that starts where flight
/// i of that route arrives, the same city: by the timetable, no earlier.
/// The ways that start in C_I without a way before them are p + r: the
/// passengers (Theorem 5.24 (a)).
Plan build(const Instance& in, const Config& config)
{
    const int n = in.n(), CI = n, CG = n + 1;
    const std::vector<Flight> flights = flightsOf(in, config.routes);
    const int count = static_cast<int>(flights.size());
    std::vector<Time> weights;
    for(int z : config.connections)
        weights.push_back(in.d[at(z)] + in.dbar[at(z)]);
    std::vector<Edge> edges;
    std::vector<Time> depart;
    if(!timetable(in, flights, threadEdges(flights, CI), config.blocks, weights, edges, depart))
        throw std::logic_error("threadConfigurations: a kept configuration has no timetable");
    // Locations of a plan: 0 is C_I, city i is i + 1, n + 1 is C_G.
    const auto location = [&](int x) { return x == CI ? 0 : x == CG ? n + 1 : x + 1; };
    struct Way
    {
        std::size_t plane = 0, first = 0, last = 0; ///< legs [first, last) of the plane
        int next = -1;                               ///< the way that takes its passenger over
        bool fromCI = false;
    };
    std::vector<Way> ways;
    std::vector<int> endsBefore(at(count), -1), startsAfter(at(count), -1);
    Plan plan;
    // Flies from `from` to `to` as soon as possible after `time`.
    const auto fly = [&](std::vector<Leg>& legs, int from, int to, Time& time, int crossing) {
        const auto leg = [&](int a, int b, Time length) {
            legs.push_back({location(a), location(b), time, time + length, -1});
            time += length;
        };
        if(from == to)
            return;
        if(from == CI && to == CG)
        {
            leg(CI, crossing, in.d[at(crossing)]);
            leg(crossing, CG, in.dbar[at(crossing)]);
        }
        else if(from == CI)
            leg(CI, to, in.d[at(to)]);
        else if(to == CG)
            leg(from, CG, in.dbar[at(from)]);
        else
            leg(from, to, in.centralFlight(from, to));
    };
    std::size_t connection = 0;
    for(const auto& block : config.blocks)
    {
        const std::size_t k = plan.planes.size();
        plan.planes.emplace_back();
        auto& legs = plan.planes.back();
        int here = CI, prev = -1;
        Time time = 0;
        for(int i : block)
        {
            const Flight& f = flights[at(i)];
            const std::size_t first = legs.size();
            const int crossing = here == CI && f.from == CG ? config.connections[connection++] : -1;
            fly(legs, here, f.from, time, crossing);
            const int id = static_cast<int>(ways.size());
            ways.push_back({k, first, legs.size(), -1, here == CI});
            endsBefore[at(i)] = id;
            if(prev >= 0)
                startsAfter[at(prev)] = id;
            legs.push_back({location(f.from), location(f.to), depart[at(i)], depart[at(i)] + f.length, -1});
            time = legs.back().arrive;
            here = f.to;
            prev = i;
        }
        const std::size_t first = legs.size();
        const int crossing = here == CI ? config.connections[connection++] : -1;
        fly(legs, here, CG, time, crossing);
        startsAfter[at(prev)] = static_cast<int>(ways.size());
        ways.push_back({k, first, legs.size(), -1, here == CI});
    }
    while(static_cast<int>(plan.planes.size()) < in.p)
    {
        const std::size_t k = plan.planes.size();
        plan.planes.emplace_back();
        Time time = 0;
        fly(plan.planes.back(), CI, CG, time, config.plain);
        ways.push_back({k, 0, plan.planes.back().size(), -1, true});
    }
    // Flight i + 1 follows flight i on its route unless flight i ends in C_I.
    for(int i = 0; i + 1 < count; ++i)
        if(flights[at(i)].to != CI && endsBefore[at(i + 1)] != startsAfter[at(i)])
            ways[at(endsBefore[at(i + 1)])].next = startsAfter[at(i)];
    // The first ways of the planes and the ways after the last flight of a
    // route have no way before them; they start in C_I.
    std::vector<char> handed(ways.size(), 0);
    for(const Way& way : ways)
        if(way.next >= 0)
            handed[at(way.next)] = 1;
    int passenger = 0;
    for(std::size_t start = 0; start < ways.size(); ++start)
    {
        if(handed[start] || !ways[start].fromCI)
            continue;
        int id = static_cast<int>(start);
        for(std::size_t steps = 0; id >= 0 && steps <= ways.size(); ++steps)
        {
            const Way& way = ways[at(id)];
            for(std::size_t l = way.first; l < way.last; ++l)
                plan.planes[way.plane][l].passenger = passenger;
            id = way.next;
        }
        ++passenger;
    }
    return plan;
}

class Search
{
public:
    Search(const Instance& instance, const std::vector<ThreadTarget>& targets, const ThreadConfigOptions& options)
        : in_(instance), n_(instance.n()), p_(instance.p), r_(instance.t - instance.p), CI_(n_), CG_(n_ + 1), limit_(options.work),
          setWork_(options.setWork == 0 ? options.work : options.setWork), floor_(options.makespanFloor)
    {
        for(int i = 0; i < n_; ++i)
            w_.push_back(in_.d[at(i)] + in_.dbar[at(i)]);
        // The cities that are Pareto-minimal for (crossing weight, cost): the
        // only ones worth a connection C_I -> z -> C_G.
        std::vector<int> order(at(n_));
        for(int i = 0; i < n_; ++i)
            order[at(i)] = i;
        std::ranges::sort(order, [&](int a, int b) { return std::pair(w_[at(a)], in_.c[at(a)]) < std::pair(w_[at(b)], in_.c[at(b)]); });
        for(int i : order)
            if(crossings_.empty() || in_.c[at(i)] < in_.c[at(crossings_.back())])
                crossings_.push_back(i);
        cheapest_ = *std::ranges::min_element(in_.c);
        // Shortest routes in the instance's flights between all locations
        // (Floyd-Warshall); there is no flight between the hubs.
        const int L = n_ + 2;
        dist_.assign(at(L * L), kFar);
        for(int a = 0; a < L; ++a)
            dist_[at(a * L + a)] = 0;
        for(int i = 0; i < n_; ++i)
        {
            dist_[at(CI_ * L + i)] = dist_[at(i * L + CI_)] = in_.d[at(i)];
            dist_[at(CG_ * L + i)] = dist_[at(i * L + CG_)] = in_.dbar[at(i)];
            for(int j = 0; j < n_; ++j)
                if(i != j)
                    dist_[at(i * L + j)] = in_.centralFlight(i, j);
        }
        for(int k = 0; k < L; ++k)
            for(int a = 0; a < L; ++a)
                for(int b = 0; b < L; ++b)
                    dist_[at(a * L + b)] = std::min(dist_[at(a * L + b)], dist_[at(a * L + k)] + dist_[at(k * L + b)]);
        for(const ThreadTarget& target : targets)
            if(target.makespan >= floor_ && target.cost >= target.costFloor)
                targets_.push_back(target);
        limits();
        routes_.resize(at(n_ + 1));
        generated_.assign(at(n_ + 1), 0);
    }

    ThreadConfigResult run()
    {
        ThreadConfigResult result;
        bool cutBefore = false;
        for(int s = r_; s <= r_ * n_ && !out_ && !targets_.empty(); ++s)
        {
            // Every set of routes through s cities lands s + p times at least.
            if(static_cast<Cost>(s + p_) * cheapest_ > maxCost_)
                break;
            const std::uint64_t cuts = setsCut_;
            chosen_.clear();
            choose(0, s, 1, 0, 0, 0);
            cutBefore = cutBefore || setsCut_ != cuts;
            if(!out_ && !cutBefore)
                result.routeCities = s;
        }
        result.complete = !out_ && setsCut_ == 0;
        if(result.complete)
            result.routeCities = r_ * n_;
        result.routeSets = routeSets_;
        result.timetables = timetables_;
        result.work = work_;
        result.setsCut = setsCut_;
        result.workCut = out_;
        for(auto& [makespan, entry] : best_)
        {
            ThreadPoint point{{entry.cost, makespan}, build(in_, entry.config), false};
            const PlanCheck check = checkPlan(in_, point.plan, CentralLegs::Allow);
            if(!check.ok || check.cost != entry.cost || check.makespan != makespan)
            {
                ++result.rejected;
                continue;
            }
            point.central = fliesCentral(point.plan, n_);
            result.points.push_back(std::move(point));
        }
        return result;
    }

private:
    struct Entry
    {
        Cost cost = 0;
        Config config;
    };
    struct Route
    {
        std::vector<int> cities;
        Time omega = 0; ///< the largest omega of its flights: no configuration with this route is faster
        Cost cost = 0;  ///< the landings of its cities
    };

    [[nodiscard]] Time W(int a, int b) const { return dist_[at(a * (n_ + 2) + b)]; }

    /// One unit of work; false once the limit is reached.
    bool spend()
    {
        if(++work_ > limit_)
            out_ = true;
        return !out_;
    }

    /// Drops the targets inside another one, and recomputes the limits.
    void limits()
    {
        // By decreasing makespan: a target is inside an earlier one when its cost is no larger.
        std::ranges::sort(targets_, [](const ThreadTarget& a, const ThreadTarget& b) {
            return std::tuple(-a.makespan, -a.cost, a.costFloor) < std::tuple(-b.makespan, -b.cost, b.costFloor);
        });
        std::vector<ThreadTarget> kept;
        Cost above = -1;
        for(const ThreadTarget& target : targets_)
            if(target.cost > above)
            {
                kept.push_back(target);
                above = target.cost;
            }
        targets_ = std::move(kept);
        maxMakespan_ = kNoTime;
        maxCost_ = -1;
        for(const ThreadTarget& target : targets_)
        {
            maxMakespan_ = std::max(maxMakespan_, target.makespan);
            maxCost_ = std::max(maxCost_, target.cost);
        }
    }

    /// Whether a configuration of cost at least `cost` and makespan at least
    /// `makespan` can be inside a target.
    [[nodiscard]] bool alive(Cost cost, Time makespan) const
    {
        if(makespan > maxMakespan_ || cost > maxCost_)
            return false;
        for(const ThreadTarget& target : targets_)
            if(makespan <= target.makespan && cost <= target.cost)
                return true;
        return false;
    }

    /// A configuration found inside a target: kept, and the targets that hold
    /// it are split into what is faster and what is cheaper.
    template <typename Make>
    void offer(Cost cost, Time makespan, const Make& make)
    {
        if(!alive(cost, makespan))
            return;
        auto it = best_.insert_or_assign(makespan, Entry{cost, make()}).first;
        for(auto next = std::next(it); next != best_.end() && next->second.cost >= cost;)
            next = best_.erase(next);
        std::vector<ThreadTarget> split;
        for(const ThreadTarget& target : targets_)
        {
            if(makespan > target.makespan || cost > target.cost)
            {
                split.push_back(target);
                continue;
            }
            if(makespan - 1 >= floor_ && makespan - 1 >= 0)
                split.push_back({makespan - 1, target.cost, target.costFloor});
            if(cost - 1 >= target.costFloor)
                split.push_back({target.makespan, cost - 1, target.costFloor});
        }
        targets_ = std::move(split);
        limits();
    }

    /// omega of the flight a -> b of duration `length`: no plan that flies it
    /// in a return route is faster (shortest routes from C_I and to C_G).
    [[nodiscard]] Time omega(int a, int b, Time length) const { return W(CI_, a) + length + W(b, CG_); }

    /// The return routes through exactly `length` cities whose flights and
    /// landings fit the targets, by increasing (omega, cost, cities).
    void generate(int length)
    {
        if(generated_[at(length)])
            return;
        generated_[at(length)] = 1;
        std::vector<Route>& out = routes_[at(length)];
        std::vector<int> cities;
        std::vector<char> used(at(n_), 0);
        const auto extend = [&](auto&& self, Time bound, Cost cost) -> void {
            if(out_)
                return;
            if(static_cast<int>(cities.size()) == length)
            {
                const int last = cities.back();
                const Time full = std::max(bound, omega(last, CI_, in_.d[at(last)]));
                if(alive(cost + p_ * cheapest_, full))
                    out.push_back({cities, full, cost});
                return;
            }
            for(int y = 0; y < n_ && !out_; ++y)
            {
                if(used[at(y)])
                    continue;
                if(!spend())
                    return;
                const int last = cities.empty() ? CG_ : cities.back();
                const Time here = std::max(bound, omega(last, y, last == CG_ ? in_.dbar[at(y)] : in_.centralFlight(last, y)));
                const Cost landings = cost + in_.c[at(y)];
                if(!alive(landings + p_ * cheapest_, here))
                    continue;
                used[at(y)] = 1;
                cities.push_back(y);
                self(self, here, landings);
                cities.pop_back();
                used[at(y)] = 0;
            }
        };
        extend(extend, 0, 0);
        std::ranges::sort(out, [](const Route& a, const Route& b) { return std::tie(a.omega, a.cost, a.cities) < std::tie(b.omega, b.cost, b.cities); });
    }

    /// Routes k.. of a set of r routes through `remaining` more cities, by
    /// non-decreasing length, and by non-decreasing rank among equal lengths:
    /// every multiset of routes once.
    void choose(int k, int remaining, int minLength, std::size_t minRank, Time bound, Cost cost)
    {
        if(out_ || targets_.empty())
            return;
        if(k == r_)
        {
            blocksOf();
            return;
        }
        const int left = r_ - k;
        for(int length = minLength; length * left <= remaining && length <= n_; ++length)
        {
            if(left == 1 && length != remaining)
                continue;
            if(remaining - length > (left - 1) * n_)
                continue;
            generate(length);
            if(out_)
                return;
            const std::vector<Route>& list = routes_[at(length)];
            for(std::size_t rank = length == minLength ? minRank : 0; rank < list.size(); ++rank)
            {
                const Route& route = list[rank];
                if(route.omega > maxMakespan_)
                    break;
                if(!spend())
                    return;
                const Time here = std::max(bound, route.omega);
                const Cost landings = cost + route.cost;
                if(!alive(landings + p_ * cheapest_, here))
                    continue;
                chosen_.push_back({length, rank});
                choose(k + 1, remaining - length, length, rank, here, landings);
                chosen_.pop_back();
                if(out_ || targets_.empty())
                    return;
            }
        }
    }

    /// The search of the blocks of the chosen routes.
    void blocksOf()
    {
        ++routeSets_;
        cities_.clear();
        for(const auto& [length, rank] : chosen_)
            cities_.push_back(routes_[at(length)][rank].cities);
        flights_ = flightsOf(in_, cities_);
        const int count = static_cast<int>(flights_.size());
        thread_ = threadEdges(flights_, CI_);
        // The first flight of a route equal to the route before it: by
        // symmetry it is placed after the first flight of that route.
        twin_.assign(at(count), -1);
        landings_ = 0;
        later_.assign(at(n_), 0);
        tail_.resize(at(count));
        {
            int flight = 0, before = -1;
            for(std::size_t k = 0; k < cities_.size(); ++k)
            {
                if(k > 0 && chosen_[k] == chosen_[k - 1])
                    twin_[at(flight)] = before;
                before = flight;
                flight += static_cast<int>(cities_[k].size()) + 1;
                for(int y : cities_[k])
                    landings_ += in_.c[at(y)];
            }
        }
        levels_.resize(at(count + 1));
        levels_[0].resize(at(count));
        for(int j = 0; j < count; ++j)
        {
            const Flight& f = flights_[at(j)];
            tail_[at(j)] = f.length + W(f.to, CG_);
            levels_[0][at(j)] = W(CI_, f.from);
            if(f.to < n_)
                ++later_[at(f.to)];
        }
        blocks_.clear();
        setEnd_ = work_ + setWork_;
        cut_ = false;
        chain_.clear();
        if(relax(levels_[0]) == kFar)
            return;
        place(0);
        if(cut_)
            ++setsCut_;
    }

    /// The least departures at least `dist` that the routes and the blocks
    /// built so far allow, every way a shortest route: the makespan of every
    /// configuration that extends them is at least the value returned, kFar
    /// if it is above every target (or there is no timetable).
    Time relax(std::vector<Time>& dist)
    {
        ++timetables_;
        const int count = static_cast<int>(flights_.size());
        const auto over = [&] {
            for(int j = 0; j < count; ++j)
                if(dist[at(j)] + tail_[at(j)] > maxMakespan_)
                    return true;
            return false;
        };
        for(int round = 0;; ++round)
        {
            bool changed = false;
            for(const Edge& e : thread_)
                if(dist[at(e.from)] + e.weight > dist[at(e.to)])
                {
                    dist[at(e.to)] = dist[at(e.from)] + e.weight;
                    changed = true;
                }
            for(const Edge& e : chain_)
                if(dist[at(e.from)] + e.weight > dist[at(e.to)])
                {
                    dist[at(e.to)] = dist[at(e.from)] + e.weight;
                    changed = true;
                }
            if(!changed)
                break;
            if(over() || round > count + 2)
                return kFar;
        }
        Time latest = 0;
        for(int j = 0; j < count; ++j)
            latest = std::max(latest, dist[at(j)] + tail_[at(j)]);
        return latest > maxMakespan_ ? kFar : latest;
    }

    /// A lower bound on the landings of every configuration that extends the
    /// blocks: those of the routes; for every block, the ways that no flight
    /// still to place can remove, and one landing at least each time its
    /// plane leaves C_I; one landing for every other plane.
    [[nodiscard]] Cost landingsBound() const
    {
        Cost total = landings_ + static_cast<Cost>(p_ - static_cast<int>(blocks_.size())) * cheapest_;
        for(const auto& block : blocks_)
        {
            int here = CI_;
            Cost ways = 0;
            for(int j : block)
            {
                const Flight& f = flights_[at(j)];
                const bool sure = f.from < n_ && f.from != here && later_[at(f.from)] == 0;
                if(here == CI_)
                    ways += sure ? in_.c[at(f.from)] : cheapest_;
                else if(sure)
                    ways += in_.c[at(f.from)];
                here = f.to;
            }
            if(here == CI_)
                ways += cheapest_;
            total += ways;
        }
        return total;
    }

    void chainOf()
    {
        chain_.clear();
        for(const auto& block : blocks_)
            for(std::size_t i = 0; i + 1 < block.size(); ++i)
            {
                const Flight& u = flights_[at(block[i])];
                chain_.push_back({block[i], block[i + 1], u.length + W(u.to, flights_[at(block[i + 1])].from)});
            }
    }

    /// Flight j at every place of every block, or in a new block.
    void place(int j)
    {
        const int count = static_cast<int>(flights_.size());
        if(j == count)
        {
            leaf();
            return;
        }
        const Flight& f = flights_[at(j)];
        if(f.to < n_)
            --later_[at(f.to)];
        // The place of the twin: this flight goes after it.
        std::size_t twinBlock = 0, twinPlace = 0;
        const bool twin = twin_[at(j)] >= 0;
        if(twin)
            for(std::size_t b = 0; b < blocks_.size(); ++b)
                for(std::size_t pos = 0; pos < blocks_[b].size(); ++pos)
                    if(blocks_[b][pos] == twin_[at(j)])
                    {
                        twinBlock = b;
                        twinPlace = pos;
                    }
        const auto attempt = [&] {
            if(!spend() || work_ > setEnd_)
            {
                cut_ = cut_ || !out_;
                return;
            }
            const Cost landings = landingsBound();
            if(landings > maxCost_)
                return;
            chainOf();
            std::vector<Time>& dist = levels_[at(j + 1)];
            dist = levels_[at(j)];
            const Time latest = relax(dist);
            if(latest == kFar || !alive(landings, latest))
                return;
            place(j + 1);
        };
        // Index-based: a deeper call may grow blocks_, and restores it.
        for(std::size_t b = twin ? twinBlock : 0; b < blocks_.size() && !out_ && !cut_ && !targets_.empty(); ++b)
            for(std::size_t pos = twin && b == twinBlock ? twinPlace + 1 : 0; pos <= blocks_[b].size() && !out_ && !cut_ && !targets_.empty(); ++pos)
            {
                blocks_[b].insert(blocks_[b].begin() + static_cast<std::ptrdiff_t>(pos), j);
                attempt();
                blocks_[b].erase(blocks_[b].begin() + static_cast<std::ptrdiff_t>(pos));
            }
        if(static_cast<int>(blocks_.size()) < p_ && !out_ && !cut_ && !targets_.empty())
        {
            blocks_.push_back({j});
            attempt();
            blocks_.pop_back();
        }
        if(f.to < n_)
            ++later_[at(f.to)];
    }

    [[nodiscard]] std::optional<Time> exact()
    {
        ++timetables_;
        weights_.clear();
        for(int z : connections_)
            weights_.push_back(w_[at(z)]);
        return timetable(in_, flights_, thread_, blocks_, weights_, edges_, depart_);
    }

    /// All the flights are placed: the connections on every Pareto-minimal
    /// city, the timetable solved exactly.
    void leaf()
    {
        Cost landings = landings_;
        int connections = 0;
        for(const auto& block : blocks_)
        {
            int here = CI_;
            for(int j : block)
            {
                const Flight& f = flights_[at(j)];
                if(here == CI_ && f.from == CG_)
                    ++connections;
                else if(f.from != here && f.from < n_)
                    landings += in_.c[at(f.from)];
                here = f.to;
            }
            if(here == CI_)
                ++connections;
        }
        connections_.assign(at(connections), crossings_.front());
        if(!spend())
            return;
        const std::optional<Time> fastest = exact();
        if(!fastest)
            return;
        connect(0, landings, *fastest);
    }

    /// Connections i.. on every Pareto-minimal city, the later ones on the
    /// fastest; `makespan` is that of the choice so far.
    void connect(std::size_t i, Cost landings, Time makespan)
    {
        const int rest = p_ - static_cast<int>(blocks_.size());
        const Cost cheap = in_.c[at(crossings_.back())];
        const Cost least = landings + static_cast<Cost>(static_cast<int>(connections_.size() - i) + rest) * cheap;
        if(!alive(least, makespan))
            return;
        if(i == connections_.size())
        {
            const std::vector<int> none{-1};
            for(int x : rest > 0 ? crossings_ : none)
            {
                const Cost total = landings + (x >= 0 ? rest * in_.c[at(x)] : 0);
                const Time latest = x >= 0 ? std::max(makespan, w_[at(x)]) : makespan;
                offer(total, latest, [&] { return Config{cities_, blocks_, connections_, x}; });
            }
            return;
        }
        for(int z : crossings_)
        {
            if(out_ || targets_.empty())
                break;
            Time here = makespan;
            if(z != crossings_.front())
            {
                connections_[i] = z;
                if(!spend() || work_ > setEnd_)
                {
                    cut_ = cut_ || !out_;
                    break;
                }
                const std::optional<Time> slower = exact();
                if(!slower)
                    break; // a slower connection has no timetable either
                here = *slower;
            }
            connect(i + 1, landings + in_.c[at(z)], here);
        }
        connections_[i] = crossings_.front();
    }

    const Instance& in_;
    int n_, p_, r_, CI_, CG_;
    std::uint64_t limit_, setWork_;
    Time floor_;
    std::vector<Time> w_;
    std::vector<int> crossings_;
    Cost cheapest_ = 0;
    std::vector<Time> dist_;
    std::vector<ThreadTarget> targets_;
    Time maxMakespan_ = 0;
    Cost maxCost_ = 0;
    std::vector<std::vector<Route>> routes_;
    std::vector<char> generated_;
    std::vector<std::pair<int, std::size_t>> chosen_;
    std::map<Time, Entry> best_;
    // The set of routes whose blocks are searched.
    std::vector<std::vector<int>> cities_;
    std::vector<Flight> flights_;
    std::vector<Edge> thread_, chain_, edges_;
    std::vector<int> twin_, later_, connections_;
    std::vector<Time> tail_, weights_, depart_;
    std::vector<std::vector<Time>> levels_;
    std::vector<std::vector<int>> blocks_;
    Cost landings_ = 0;
    std::uint64_t setEnd_ = 0;
    bool cut_ = false;
    std::uint64_t work_ = 0, timetables_ = 0, routeSets_ = 0, setsCut_ = 0;
    bool out_ = false;
};
} // namespace

bool threadConfigurationsApply(const Instance& instance)
{
    return !instance.symmetric() && instance.t >= instance.p + 2 && instance.central.has_value() && !checkFlights(instance).a1ns;
}

ThreadConfigResult threadConfigurations(const Instance& instance, const std::vector<ThreadTarget>& targets, const ThreadConfigOptions& options)
{
    instance.validate();
    if(instance.t <= instance.p)
        throw std::invalid_argument("threadConfigurations: needs t > p");
    Search search(instance, targets, options);
    return search.run();
}
} // namespace zeno
