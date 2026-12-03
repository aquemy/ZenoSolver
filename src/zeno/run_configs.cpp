#include <zeno/run_configs.hpp>

#include <zeno/flights.hpp>

#include <algorithm>
#include <limits>
#include <map>
#include <optional>
#include <stdexcept>
#include <utility>

namespace zeno
{
namespace
{
std::size_t at(int v) { return static_cast<std::size_t>(v); }

constexpr Time kNoTime = std::numeric_limits<Time>::min();

/// A run configuration: the cities of the return route, the blocks (indices
/// of the flights of the route: flight i goes from stop i to stop i + 1, the
/// stops being C_G, the cities, C_I), and the cities of the crossings.
struct Config
{
    std::vector<int> route;
    std::vector<std::vector<int>> blocks;
    int before = -1; ///< city of the crossing C_I -> z -> C_G before the flight out of C_G, -1 if none
    int after = -1;  ///< city of the crossing after the flight into C_I, -1 if none
    int plain = -1;  ///< city of the planes without block, -1 if every plane has one
};

/// The timetable of a configuration: a system of difference constraints on
/// the departures, solved as a longest path from a source.
struct Timetable
{
    bool feasible = false;
    Time makespan = 0;       ///< latest arrival of a plane with a block
    Cost cost = 0;           ///< landings of the planes with a block, but the crossings'
    int before = 0, after = 0; ///< crossings needed (0 or 1 each)
    std::vector<Time> depart; ///< earliest departure of every flight of the route
};

class Enumerator
{
public:
    Enumerator(const Instance& instance, const Front& known, const RunConfigOptions& options)
        : in_(instance), n_(instance.n()), p_(instance.p), limit_(options.work)
    {
        for(int i = 0; i < n_; ++i)
            w_.push_back(in_.d[at(i)] + in_.dbar[at(i)]);
        // The cities that are Pareto-minimal for (crossing weight, cost): the
        // only ones worth a crossing C_I -> z -> C_G.
        std::vector<int> order(at(n_));
        for(int i = 0; i < n_; ++i)
            order[at(i)] = i;
        std::ranges::sort(order, [&](int a, int b) { return std::pair(w_[at(a)], in_.c[at(a)]) < std::pair(w_[at(b)], in_.c[at(b)]); });
        for(int i : order)
            if(crossings_.empty() || in_.c[at(i)] < in_.c[at(crossings_.back())])
                crossings_.push_back(i);
        cheapest_ = *std::ranges::min_element(in_.c);
        fromCI_ = shortest(in_.d, in_.dbar);
        toCG_ = shortest(in_.dbar, in_.d);
        hubToHub_ = fromCI_[at(n_)];
        for(const FrontPoint& q : known)
            offer(q.cost, q.makespan, nullptr);
    }

    RunConfigResult run()
    {
        RunConfigResult result;
        std::vector<char> used(at(n_), 0);
        for(int k = 1; k <= n_ && !out_; ++k)
        {
            route_.clear();
            extend(k, used, 0, 0);
            if(!out_)
                result.routeCities = k;
        }
        result.complete = !out_;
        result.evaluated = evaluated_;
        for(auto& [makespan, entry] : best_)
        {
            if(!entry.config)
                continue;
            RunPoint point{{entry.cost, makespan}, build(*entry.config), false};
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
        std::optional<Config> config; ///< nothing for a point of `known`
    };

    /// Shortest routes from a hub in the instance's flights: to every city
    /// (entries 0..n-1) and to the other hub (entry n). `near` are the
    /// durations to that hub, `far` to the other one. Dense Dijkstra, O(n^2).
    [[nodiscard]] std::vector<Time> shortest(const std::vector<Time>& near, const std::vector<Time>& far) const
    {
        constexpr Time unreached = std::numeric_limits<Time>::max();
        std::vector<Time> dist(near);
        dist.push_back(unreached);
        std::vector<char> done(at(n_ + 1), 0);
        for(int round = 0; round <= n_; ++round)
        {
            int best = -1;
            for(int i = 0; i <= n_; ++i)
                if(!done[at(i)] && dist[at(i)] != unreached && (best < 0 || dist[at(i)] < dist[at(best)]))
                    best = i;
            if(best < 0)
                break;
            done[at(best)] = 1;
            for(int i = 0; i <= n_; ++i)
                if(!done[at(i)])
                {
                    const Time flight = best == n_ ? far[at(i)] : i == n_ ? far[at(best)] : in_.centralFlight(best, i);
                    dist[at(i)] = std::min(dist[at(i)], dist[at(best)] + flight);
                }
        }
        return dist;
    }

    /// Whether a known or enumerated point weakly dominates (cost, makespan).
    [[nodiscard]] bool dominated(Cost cost, Time makespan) const
    {
        auto it = best_.upper_bound(makespan);
        return it != best_.begin() && std::prev(it)->second.cost <= cost;
    }

    void offer(Cost cost, Time makespan, const Config* config)
    {
        if(dominated(cost, makespan))
            return;
        auto it = best_.insert_or_assign(makespan, Entry{cost, config ? std::optional<Config>(*config) : std::nullopt}).first;
        for(auto next = std::next(it); next != best_.end() && next->second.cost >= cost;)
            next = best_.erase(next);
    }

    /// Routes of exactly k cities that extend route_; `bound` and `cost` are
    /// the lower bounds on the makespan and on the landings of the prefix.
    void extend(int k, std::vector<char>& used, Time bound, Cost cost)
    {
        if(out_)
            return;
        const int last = route_.empty() ? -1 : route_.back();
        if(static_cast<int>(route_.size()) == k)
        {
            // The flight into C_I: dist(C_I, y) + d_y + dist(C_I, C_G).
            const Time full = std::max(bound, fromCI_[at(last)] + in_.d[at(last)] + hubToHub_);
            if(!dominated(cost + p_ * cheapest_, full))
                partition();
            return;
        }
        for(int y = 0; y < n_ && !out_; ++y)
        {
            if(used[at(y)])
                continue;
            if(++work_ > limit_)
            {
                out_ = true;
                return;
            }
            // The flight into y: out of C_G, or from the city before.
            const Time flight = last < 0 ? hubToHub_ + in_.dbar[at(y)] + toCG_[at(y)]
                                         : fromCI_[at(last)] + in_.centralFlight(last, y) + toCG_[at(y)];
            const Time here = std::max(bound, flight);
            const Cost landings = cost + in_.c[at(y)];
            if(dominated(landings + p_ * cheapest_, here))
                continue;
            used[at(y)] = 1;
            route_.push_back(y);
            extend(k, used, here, landings);
            route_.pop_back();
            used[at(y)] = 0;
        }
    }

    /// Every partition of the flights of route_ into at most p ordered blocks.
    void partition()
    {
        blocks_.clear();
        place(0, static_cast<int>(route_.size()) + 1);
    }

    void place(int flight, int flights)
    {
        if(out_)
            return;
        if(flight == flights)
        {
            evaluate();
            return;
        }
        // Index-based: a deeper call may grow blocks_, and restores it.
        for(std::size_t b = 0; b < blocks_.size(); ++b)
            for(std::size_t pos = 0; pos <= blocks_[b].size(); ++pos)
            {
                blocks_[b].insert(blocks_[b].begin() + static_cast<std::ptrdiff_t>(pos), flight);
                place(flight + 1, flights);
                blocks_[b].erase(blocks_[b].begin() + static_cast<std::ptrdiff_t>(pos));
            }
        if(static_cast<int>(blocks_.size()) < p_)
        {
            blocks_.push_back({flight});
            place(flight + 1, flights);
            blocks_.pop_back();
        }
    }

    /// The timetable of (route, blocks) with crossings of weights wa (before
    /// the flight out of C_G) and wb (after the flight into C_I).
    [[nodiscard]] Timetable timetable(const std::vector<int>& route, const std::vector<std::vector<int>>& blocks, Time wa, Time wb)
    {
        ++evaluated_;
        ++work_;
        const int flights = static_cast<int>(route.size()) + 1;
        const int source = flights, sink = flights + 1;
        // Stop i: -2 is C_G, -1 is C_I, otherwise a city.
        const auto stop = [&](int i) { return i == 0 ? -2 : i == flights ? -1 : route[at(i - 1)]; };
        const auto length = [&](int i) {
            const int a = stop(i), b = stop(i + 1);
            return a == -2 ? in_.dbar[at(b)] : b == -1 ? in_.d[at(a)] : in_.centralFlight(a, b);
        };
        edges_.clear();
        for(int i = 0; i + 1 < flights; ++i)
            edges_.push_back({i + 1, i, -length(i)}); // depart(i + 1) <= depart(i) + length(i)
        Timetable out;
        for(const auto& block : blocks)
        {
            int here = -1, prev = -1;
            for(int i : block)
            {
                const int a = stop(i), b = stop(i + 1);
                Time move = 0;
                if(a == -2)
                {
                    if(here == -1)
                    {
                        move = wa;
                        ++out.before;
                    }
                    else
                        move = in_.dbar[at(here)];
                }
                else if(here == a)
                    move = 0;
                else
                {
                    move = here == -1 ? in_.d[at(a)] : in_.centralFlight(here, a);
                    out.cost += in_.c[at(a)];
                }
                if(prev < 0)
                    edges_.push_back({source, i, move});
                else
                    edges_.push_back({prev, i, length(prev) + move});
                if(b != -1)
                    out.cost += in_.c[at(b)];
                here = b;
                prev = i;
            }
            Time move = 0;
            if(here == -1)
            {
                move = wb;
                ++out.after;
            }
            else
                move = in_.dbar[at(here)];
            edges_.push_back({prev, sink, length(prev) + move});
        }
        std::vector<Time>& dist = out.depart;
        dist.assign(at(flights + 2), kNoTime);
        dist[at(source)] = 0;
        for(int round = 0; round < flights + 3; ++round)
        {
            bool changed = false;
            for(const Edge& e : edges_)
                if(dist[at(e.from)] != kNoTime && dist[at(e.from)] + e.weight > dist[at(e.to)])
                {
                    dist[at(e.to)] = dist[at(e.from)] + e.weight;
                    changed = true;
                }
            if(!changed)
            {
                out.feasible = true;
                out.makespan = dist[at(sink)];
                dist.resize(at(flights));
                return out;
            }
        }
        return out; // a positive cycle: no timetable
    }

    void evaluate()
    {
        if(work_ >= limit_)
        {
            out_ = true;
            return;
        }
        const Timetable bare = timetable(route_, blocks_, 0, 0);
        if(!bare.feasible)
            return;
        const int rest = p_ - static_cast<int>(blocks_.size());
        const Cost least = bare.cost + (bare.before + bare.after + rest) * cheapest_;
        if(dominated(least, bare.makespan))
            return;
        const std::vector<int> none{-1};
        for(int za : bare.before ? crossings_ : none)
            for(int zb : bare.after ? crossings_ : none)
            {
                Time makespan = bare.makespan;
                if(za >= 0 || zb >= 0)
                {
                    const Timetable t = timetable(route_, blocks_, za >= 0 ? w_[at(za)] : 0, zb >= 0 ? w_[at(zb)] : 0);
                    if(!t.feasible)
                        continue;
                    makespan = t.makespan;
                }
                const Cost cost = bare.cost + (za >= 0 ? in_.c[at(za)] : 0) + (zb >= 0 ? in_.c[at(zb)] : 0);
                for(int x : rest > 0 ? crossings_ : none)
                {
                    const Cost total = cost + (x >= 0 ? rest * in_.c[at(x)] : 0);
                    const Time latest = x >= 0 ? std::max(makespan, w_[at(x)]) : makespan;
                    if(dominated(total, latest))
                        continue;
                    const Config config{route_, blocks_, za, zb, x};
                    offer(total, latest, &config);
                }
            }
    }

    /// The plan of a configuration, with its earliest timetable. The flights
    /// of the route are empty; every other leg carries a passenger. A plane's
    /// legs between two flights of the route (or before its first, or after
    /// its last) form a piece, flown by one passenger. The piece that ends in
    /// y_i, before flight i + 1 leaves it, hands its passenger to the piece
    /// that starts in y_i when flight i arrives: by the timetable, no earlier.
    [[nodiscard]] Plan build(const Config& config)
    {
        const int flights = static_cast<int>(config.route.size()) + 1;
        const int goal = n_ + 1;
        const Time wa = config.before >= 0 ? w_[at(config.before)] : 0;
        const Time wb = config.after >= 0 ? w_[at(config.after)] : 0;
        const Timetable t = timetable(config.route, config.blocks, wa, wb);
        if(!t.feasible)
            throw std::logic_error("runConfigurations: a kept configuration has no timetable");
        const auto location = [&](int i) { return i == 0 ? goal : i == flights ? 0 : config.route[at(i - 1)] + 1; };
        struct Piece
        {
            std::size_t plane = 0, first = 0, last = 0; ///< legs [first, last) of the plane
            int next = -1;                               ///< the piece that takes its passenger over
            bool fromCI = false;
        };
        std::vector<Piece> pieces;
        std::vector<int> endsBefore(at(flights), -1), startsAfter(at(flights), -1);
        Plan plan;
        // Flies from `from` to `to` (locations) as soon as possible after `time`.
        const auto fly = [&](std::vector<Leg>& legs, int from, int to, Time& time, int crossing) {
            const auto leg = [&](int a, int b, Time length) {
                legs.push_back({a, b, time, time + length, -1});
                time += length;
            };
            if(from == to)
                return;
            if(from == 0 && to == goal)
            {
                leg(0, crossing + 1, in_.d[at(crossing)]);
                leg(crossing + 1, goal, in_.dbar[at(crossing)]);
            }
            else if(from == 0)
                leg(0, to, in_.d[at(to - 1)]);
            else if(to == goal)
                leg(from, goal, in_.dbar[at(from - 1)]);
            else
                leg(from, to, in_.centralFlight(from - 1, to - 1));
        };
        for(const auto& block : config.blocks)
        {
            const std::size_t k = plan.planes.size();
            plan.planes.emplace_back();
            auto& legs = plan.planes.back();
            int here = 0, prev = -1;
            Time time = 0;
            for(int i : block)
            {
                const std::size_t first = legs.size();
                fly(legs, here, location(i), time, config.before);
                const int id = static_cast<int>(pieces.size());
                pieces.push_back({k, first, legs.size(), -1, here == 0});
                endsBefore[at(i)] = id;
                if(prev >= 0)
                    startsAfter[at(prev)] = id;
                legs.push_back({location(i), location(i + 1), t.depart[at(i)], 0, -1});
                legs.back().arrive = legs.back().depart + (i == 0 ? in_.dbar[at(config.route.front())]
                                                           : i + 1 == flights ? in_.d[at(config.route.back())]
                                                                              : in_.centralFlight(config.route[at(i - 1)], config.route[at(i)]));
                time = legs.back().arrive;
                here = location(i + 1);
                prev = i;
            }
            const std::size_t first = legs.size();
            fly(legs, here, goal, time, config.after);
            startsAfter[at(prev)] = static_cast<int>(pieces.size());
            pieces.push_back({k, first, legs.size(), -1, here == 0});
        }
        while(static_cast<int>(plan.planes.size()) < p_)
        {
            const std::size_t k = plan.planes.size();
            plan.planes.emplace_back();
            Time time = 0;
            fly(plan.planes.back(), 0, goal, time, config.plain);
            pieces.push_back({k, 0, plan.planes.back().size(), -1, true});
        }
        // The piece that ends before flight i (i >= 1, in the city y_i) hands
        // over to the piece that starts after flight i - 1, in the same city.
        for(int i = 1; i < flights; ++i)
            if(endsBefore[at(i)] != startsAfter[at(i - 1)])
                pieces[at(endsBefore[at(i)])].next = startsAfter[at(i - 1)];
        int passenger = 0;
        for(std::size_t start = 0; start < pieces.size(); ++start)
        {
            if(!pieces[start].fromCI || pieces[start].first == pieces[start].last)
                continue;
            int id = static_cast<int>(start);
            for(std::size_t steps = 0; id >= 0 && steps <= pieces.size(); ++steps)
            {
                const Piece& piece = pieces[at(id)];
                for(std::size_t l = piece.first; l < piece.last; ++l)
                    plan.planes[piece.plane][l].passenger = passenger;
                id = piece.next;
            }
            ++passenger;
        }
        return plan;
    }

    struct Edge
    {
        int from = 0, to = 0;
        Time weight = 0;
    };

    const Instance& in_;
    int n_, p_;
    std::uint64_t limit_;
    std::vector<Time> w_;
    std::vector<int> crossings_;
    Cost cheapest_ = 0;
    std::vector<Time> fromCI_, toCG_;
    Time hubToHub_ = 0;
    std::map<Time, Entry> best_;
    std::vector<int> route_;
    std::vector<std::vector<int>> blocks_;
    std::vector<Edge> edges_;
    std::uint64_t evaluated_ = 0, work_ = 0;
    bool out_ = false;
};
} // namespace

bool runConfigurationsApply(const Instance& instance)
{
    return !instance.symmetric() && instance.p >= 2 && instance.t == instance.p + 1 && instance.central.has_value() &&
           !checkFlights(instance).a1ns;
}

RunConfigResult runConfigurations(const Instance& instance, const Front& known, const RunConfigOptions& options)
{
    instance.validate();
    if(instance.t != instance.p + 1)
        throw std::invalid_argument("runConfigurations: needs t = p + 1");
    Enumerator enumerator(instance, known, options);
    return enumerator.run();
}
} // namespace zeno
