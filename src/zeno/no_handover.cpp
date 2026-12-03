#include <zeno/no_handover.hpp>

#include <zeno/breakpoints.hpp>

#include <algorithm>
#include <cstdlib>
#include <map>
#include <mutex>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace zeno
{
namespace
{
/// The rows Odd_0, ..., Odd_planes of the DP at one level, for u = 0..landings.
std::vector<std::vector<Cost>> oddRows(const OnePlaneTable& table, int planes, int landings, Time level)
{
    const auto width = static_cast<std::size_t>(landings) + 1;
    std::vector<std::vector<Cost>> rows(static_cast<std::size_t>(planes) + 1, std::vector<Cost>(width, kInfCost));
    rows[0][0] = 0;
    for(std::size_t j = 1; j < rows.size(); ++j)
    {
        const auto& prev = rows[j - 1];
        auto& cur = rows[j];
        for(int u = 1; u <= landings; ++u)
        {
            Cost best = kInfCost;
            for(int r = 1; r <= u; r += 2)
            {
                const Cost rest = prev[static_cast<std::size_t>(u - r)];
                if(isInf(rest))
                    continue;
                best = std::min(best, addCost(table(r, level), rest));
            }
            cur[static_cast<std::size_t>(u)] = best;
        }
    }
    return rows;
}
} // namespace

Cost oddPartitionCost(const OnePlaneTable& table, int planes, int landings, Time level)
{
    if(landings < 0 || planes < 0 || landings > table.maxLandings() || level > table.maxLevel())
        throw std::invalid_argument("oddPartitionCost: level or landings outside the table");
    return oddRows(table, planes, landings, level)[static_cast<std::size_t>(planes)][static_cast<std::size_t>(landings)];
}

std::vector<std::vector<int>> oddPartition(const OnePlaneTable& table, int planes, int landings, Time level)
{
    const auto rows = oddRows(table, planes, landings, level);
    if(isInf(rows[static_cast<std::size_t>(planes)][static_cast<std::size_t>(landings)]))
        throw std::invalid_argument("oddPartition: no odd partition within this level");
    std::vector<std::vector<int>> groups;
    int u = landings;
    for(int j = planes; j > 0; --j)
    {
        const Cost target = rows[static_cast<std::size_t>(j)][static_cast<std::size_t>(u)];
        int size = -1;
        for(int r = 1; r <= u && size < 0; r += 2)
        {
            const Cost rest = rows[static_cast<std::size_t>(j - 1)][static_cast<std::size_t>(u - r)];
            if(!isInf(rest) && addCost(table(r, level), rest) == target)
                size = r;
        }
        if(size < 0)
            throw std::logic_error("oddPartition: inconsistent rows");
        groups.push_back(table.witness(size, level));
        u -= size;
    }
    return groups;
}

Plan crossingPlan(const Instance& instance, const std::vector<std::vector<int>>& groups)
{
    const int n = instance.n();
    const int goal = n + 1;
    Plan plan;
    int passenger = 0;
    for(const auto& group : groups)
    {
        std::vector<Leg> legs;
        Time now = 0;
        bool fromInitial = true;
        for(const int x : group)
        {
            const auto i = static_cast<std::size_t>(x);
            if(fromInitial)
            {
                const Time land = now + instance.d[i];
                const Time back = land + instance.dbar[i];
                legs.push_back({0, x + 1, now, land, passenger});
                legs.push_back({x + 1, goal, land, back, passenger});
                ++passenger;
                now = back;
            }
            else
            {
                const Time land = now + instance.dbar[i];
                const Time back = land + instance.d[i];
                legs.push_back({goal, x + 1, now, land, -1});
                legs.push_back({x + 1, 0, land, back, -1});
                now = back;
            }
            fromInitial = !fromInitial;
        }
        plan.planes.push_back(std::move(legs));
    }
    return plan;
}

bool hasHandover(const Plan& plan)
{
    std::map<int, std::size_t> planeOf;
    for(std::size_t k = 0; k < plan.planes.size(); ++k)
        for(const Leg& leg : plan.planes[k])
        {
            if(leg.passenger < 0)
                continue;
            const auto [it, inserted] = planeOf.emplace(leg.passenger, k);
            if(!inserted && it->second != k)
                return true;
        }
    return false;
}

bool hubTrianglesCI(const Instance& instance)
{
    const int n = instance.n();
    for(int i = 0; i < n; ++i)
        for(int j = 0; j < n; ++j)
            if(i != j && instance.centralFlight(i, j) < std::abs(instance.d[static_cast<std::size_t>(i)] - instance.d[static_cast<std::size_t>(j)]))
                return false;
    return true;
}

NoHandoverResult solveNoHandover(const Instance& instance, unsigned threads, bool plans)
{
    instance.validate();
    const int n = instance.n();
    const int landings = instance.landings();
    std::vector<Time> w(static_cast<std::size_t>(n));
    for(std::size_t i = 0; i < w.size(); ++i)
        w[i] = instance.d[i] + instance.dbar[i];
    const Time wmax = *std::ranges::max_element(w);
    NoHandoverResult result;
    result.highestLevel = static_cast<Time>(landings) * wmax;
    // Every w(X_k) is a multiple of the gcd g of the weights, so E_odd is
    // constant between two multiples of g: the table is built in units of g.
    Time g = 0;
    for(const Time x : w)
        g = std::gcd(g, x);
    g = std::max<Time>(g, 1);
    for(Time& x : w)
        x /= g;
    const Time hi = result.highestLevel / g;
    const OnePlaneTable table(w, instance.c, landings, hi);
    std::uint64_t evaluations = 0;
    std::mutex count;
    const auto value = [&](Time level) {
        {
            const std::lock_guard lock(count);
            ++evaluations;
        }
        return oddPartitionCost(table, instance.p, landings, level);
    };
    const Time lo = 0;
    const auto points = breakpoints(lo, value(lo), hi, value(hi), value, threads);
    result.evaluations = evaluations;
    for(const auto& [level, cost] : points)
        if(!isInf(cost))
            result.front.push_back({cost, level * g});
    if(plans)
        for(const FrontPoint& point : result.front)
        {
            auto groups = oddPartition(table, instance.p, landings, point.makespan / g);
            Plan plan = crossingPlan(instance, groups);
            const PlanCheck check = checkPlan(instance, plan);
            if(!check.ok || check.cost != point.cost || check.makespan != point.makespan || hasHandover(plan))
                throw std::logic_error("solveNoHandover: the plan of the point (" + std::to_string(point.cost) + ", " +
                                       std::to_string(point.makespan) + ") does not check: " + check.error);
            result.groups.push_back(std::move(groups));
            result.plans.push_back(std::move(plan));
        }
    return result;
}
} // namespace zeno
