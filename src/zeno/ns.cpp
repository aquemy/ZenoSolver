#include <zeno/ns.hpp>

#include <zeno/breakpoints.hpp>
#include <zeno/forest.hpp>
#include <zeno/no_handover.hpp>
#include <zeno/one_plane.hpp>
#include <zeno/parallel.hpp>
#include <zeno/reduce.hpp>
#include <zeno/ns_search.hpp>
#include <zeno/roles.hpp>
#include <zeno/run_configs.hpp>
#include <zeno/thread_configs.hpp>

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <iterator>
#include <limits>
#include <map>
#include <optional>
#include <set>
#include <mutex>
#include <stdexcept>
#include <string>

namespace zeno
{
namespace
{
/// Smallest level in [lo, hi] at which the non-increasing f is finite (f(hi) finite).
template<class F>
Time firstFinite(Time lo, Time hi, F f)
{
    while(lo < hi)
    {
        const Time mid = lo + (hi - lo) / 2;
        if(isInf(f(mid)))
            lo = mid + 1;
        else
            hi = mid;
    }
    return lo;
}
} // namespace

bool BracketResult::fastestByWork() const
{
    return !upper.empty() && work.bound == upper.front().makespan;
}

bool BracketResult::exact() const
{
    if(upper.empty() || !(fastestLower == upper.front().makespan || fastestByWork() || fastestPrice))
        return false;
    for(std::size_t i = 0; i < gapProof.size(); ++i)
        if(gapProof[i] == GapProof::Open && !(i < gapPrice.size() && gapPrice[i]) && !bySplit(i))
            return false;
    return true;
}

std::size_t applySplits(const Instance& instance, BracketResult& result, const std::vector<SplitProof>& proofs)
{
    result.gapSplit.assign(result.gapProof.size(), std::nullopt);
    if(proofs.empty() || result.onePlane())
        return 0;
    const FlightAssumptions flights = checkFlights(instance);
    if(!flights.hubTriangles)
        return 0;
    const bool dominated = flights.schedDominated();
    std::size_t certified = 0;
    for(std::size_t i = 0; i < result.gapProof.size(); ++i)
    {
        const bool proved = result.gapProof[i] == GapProof::Relaxed || (dominated && result.gapProof[i] != GapProof::Open);
        if(proved || (i < result.gapPrice.size() && result.gapPrice[i]))
            continue;
        for(const SplitProof& proof : proofs)
        {
            if(proof.level != result.upper[i + 1].makespan - 1)
                continue;
            const SplitEvaluation e = evaluateSplit(instance, proof);
            if(e.verified && e.bound >= result.upper[i].cost)
            {
                result.gapSplit[i] = proof;
                ++certified;
                break;
            }
        }
    }
    return certified;
}

bool BracketResult::usesPriceCentral() const
{
    return fastestPriceCentral || std::ranges::any_of(gapPriceCentral, [](char c) { return c != 0; });
}

bool BracketResult::fliesCentral() const
{
    return std::ranges::any_of(centralFlights, [](char c) { return c != 0; });
}

bool BracketResult::onePlane() const
{
    return fastestProof == GapProof::Odd && std::ranges::all_of(gapProof, [](GapProof g) { return g == GapProof::Odd; });
}

std::vector<std::string> BracketResult::assumptions() const
{
    if(onePlane())
        return {kHubTrianglesCI};
    const auto needsA1 = [](GapProof g) { return g != GapProof::Open && g != GapProof::Relaxed; };
    std::vector<std::string> out;
    if(needsA1(fastestProof) || std::ranges::any_of(gapProof, needsA1))
        out.push_back("A1-NS");
    return out;
}

bool onePlaneRoute(const Instance& instance)
{
    return instance.p == 1 && hubTrianglesCI(instance);
}

BracketResult solveOnePlane(const Instance& instance, const SolveOptions& options)
{
    instance.validate();
    if(!onePlaneRoute(instance))
        throw std::invalid_argument("solveOnePlane: the instance needs one plane and central flights that satisfy the hub triangles through C_I (H)");
    const auto start = std::chrono::steady_clock::now();
    const NoHandoverResult nh = solveNoHandover(instance, options.threads, options.plans);
    if(nh.front.empty())
        throw std::logic_error("solveOnePlane: empty front");
    BracketResult result;
    result.upper = nh.front;
    result.plans = nh.plans;
    const std::size_t gaps = result.upper.size() - 1;
    // Corollary 5.18: no plan is faster than the first point, and a plan
    // faster than point i + 1 costs at least the cost of point i.
    result.fastestLower = result.upper.front().makespan;
    result.fastestProof = GapProof::Odd;
    result.work = workBound(instance);
    result.gapProof.assign(gaps, GapProof::Odd);
    for(std::size_t i = 0; i < gaps; ++i)
        result.gapLower.push_back(result.upper[i].cost);
    result.gapMultipliers.assign(gaps, {});
    result.openReason.assign(gaps, BracketResult::OpenReason::None);
    result.gapPrice.assign(gaps, std::nullopt);
    result.gapPriceCentral.assign(gaps, 0);
    result.runPoint.assign(result.upper.size(), 0);
    result.centralFlights.assign(result.upper.size(), 0);
    // For the statistics, as solveBracket records them: lemma R and the role
    // relaxation at every gap's level, and lemma R's bound on the fastest
    // makespan. They certify nothing here.
    const ReducedInstance r = reduce(instance);
    const Time maxLevel = std::max<Time>((result.upper.back().makespan - 1) / r.makespanPerLevel, 0);
    const OnePlaneTable Glow(r.low, r.c, r.maxGroup(), maxLevel, options.table, options.switches.tableMerge);
    const RoleRelaxation roles(r, maxLevel);
    const auto relaxedAt = [&](Time T) { return T < 0 ? kInfCost : relaxedCost(r, Glow, T); };
    result.fastestRelaxed = isInf(relaxedAt(maxLevel)) ? result.upper.back().makespan : r.makespanPerLevel * firstFinite(0, maxLevel, relaxedAt);
    result.gapBounds.assign(gaps, {});
    for(std::size_t i = 0; i < gaps; ++i)
    {
        const Time T = (result.upper[i + 1].makespan - 1) / r.makespanPerLevel;
        result.gapBounds[i].relaxed = relaxedAt(T);
        result.gapBounds[i].roles = roles.bound(T);
    }
    auto& stats = result.stats;
    stats.lowestLevel = r.lowestLevel();
    stats.highestLevel = r.highestLevel();
    stats.scale = r.scale;
    stats.reducedCities = r.n();
    stats.maxTree = 1;
    stats.levels = static_cast<std::uint64_t>(stats.highestLevel - stats.lowestLevel + 1);
    stats.exactCalls = nh.evaluations;
    stats.secondsExact = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    return result;
}

BracketResult solveBracket(const Instance& instance, const SolveOptions& options)
{
    instance.validate();
    if(options.switches.onePlane && onePlaneRoute(instance))
        return solveOnePlane(instance, options);
    setThreadPool(options.switches.threadPool);
    const auto start = std::chrono::steady_clock::now();
    const unsigned threads = workerCount(options.threads);
    // Two orientations of a link forest: every plane picks up at most once
    // (the instance itself), or drops off at most once (the time reversal of
    // the mirrored instance).
    const Instance mirror = mirrored(instance);
    const ReducedInstance r = reduce(instance);
    const ReducedInstance rm = reduce(mirror);
    const Time lo = r.lowestLevel(), hi = r.highestLevel();
    const OnePlaneTable G(r.fill, r.c, r.maxGroup(), hi, options.table, options.switches.tableMerge);
    const OnePlaneTable Gm(rm.fill, rm.c, rm.maxGroup(), hi, options.table, options.switches.tableMerge);
    const int Q = r.maxTree();

    BracketResult result;
    // The work bound (Proposition 3.7): the only bound that reads the central
    // flights. It is not used below, so the bracket and its proofs are what
    // they were without it; it certifies the fastest point when they do not.
    result.work = workBound(instance);
    auto& stats = result.stats;
    stats.lowestLevel = lo;
    stats.highestLevel = hi;
    stats.scale = r.scale;
    stats.reducedCities = r.n();
    stats.maxTree = Q;
    stats.levels = static_cast<std::uint64_t>(hi - lo + 1);

    std::mutex mutex;
    const auto upperAt = [&](Time T) {
        LevelStats work;
        const Cost u = std::min(forestCost(r, G, T, Q, &work), forestCost(rm, Gm, T, Q, &work));
        const std::scoped_lock lock(mutex);
        ++stats.exactCalls;
        stats.work.states += work.states;
        stats.work.relaxations += work.relaxations;
        return u;
    };

    // 1. Breakpoints of the forest bound, then a simulated plan for each.
    const Time first = firstFinite(lo, hi, upperAt);
    const auto points = breakpoints(first, upperAt(first), hi, upperAt(hi), upperAt, threads);
    std::vector<FrontPoint> achieved(points.size());
    std::vector<Plan> plans(points.size());
    parallelFor(points.size(), threads, [&](std::size_t i) {
        const auto [T, cost] = points[i];
        const ForestProgram direct(r, G, T, Q);
        Plan plan;
        if(direct.value() == cost)
            plan = buildPlan(instance, r, direct.reconstruct());
        else
        {
            const ForestProgram reversed(rm, Gm, T, Q);
            if(reversed.value() != cost)
                throw std::logic_error("solveBracket: no orientation realises a breakpoint");
            plan = mirrorPlan(buildPlan(mirror, rm, reversed.reconstruct()), instance.n());
        }
        const PlanCheck check = checkPlan(instance, plan);
        if(!check.ok || check.cost != cost)
            throw std::logic_error("solveBracket: a forest plan fails its check: " + (check.ok ? std::string("cost") : check.error));
        achieved[i] = {check.cost, check.makespan};
        plans[i] = std::move(plan);
    });
    // Achieved points and their plans; the upper front is their Pareto set
    // (waiting can delay a plan past its level, so filter the simulated points).
    std::vector<std::pair<FrontPoint, Plan>> candidates;
    for(std::size_t i = 0; i < achieved.size(); ++i)
        candidates.emplace_back(achieved[i], std::move(plans[i]));
    const auto rebuildUpper = [&] {
        std::vector<FrontPoint> pts;
        for(const auto& c : candidates)
            pts.push_back(c.first);
        result.upper = paretoFilter(pts);
    };
    rebuildUpper();

    // 2. Lower bounds, on tables covering every gap level.
    //  - lemma R: per-plane groups with weights min(drop, pick); no assumption.
    //  - roles (Corollary 5.4, A1-NS): every plan is weakly dominated by a role
    //    configuration, in which each plane flies an odd number >= 1 of
    //    crossings (weight fill) and its other landings weigh at least
    //    min(drop, pick); and, as drop-offs and pick-ups pair up city by
    //    city, the loads of all planes add up to fill(X), so the largest is
    //    at least fill(X) / p.
    //  - balanced (Corollary 5.4, A1-NS): the cheapest balanced role
    //    configuration itself (BalancedRoles), on the gaps the others leave open.
    const Time maxLevel = std::max(hi, (result.upper.back().makespan - 1) / r.makespanPerLevel);
    const OnePlaneTable Glow(r.low, r.c, r.maxGroup(), maxLevel, options.table, options.switches.tableMerge);
    const OnePlaneTable Gfill(r.fill, r.c, r.maxGroup(), maxLevel, options.table, options.switches.tableMerge);
    const RoleRelaxation roles(r, maxLevel);
    const auto relaxedAt = [&](Time T) { return T < 0 ? kInfCost : relaxedCost(r, Glow, T); };
    const auto rolesAt = [&](Time T) { return roles.bound(T); };
    const Time fastestRelaxed = firstFinite(0, maxLevel, relaxedAt);
    const Time fastestRoles = firstFinite(fastestRelaxed, maxLevel, rolesAt);
    result.fastestLower = result.fastestRelaxed = r.makespanPerLevel * fastestRelaxed;
    if(r.makespanPerLevel * fastestRoles > result.fastestLower)
    {
        result.fastestLower = r.makespanPerLevel * fastestRoles;
        result.fastestProof = GapProof::Roles;
    }
    const auto gapLevel = [&](std::size_t i) { return (result.upper[i + 1].makespan - 1) / r.makespanPerLevel; };
    // The two bounds of every gap, kept for result.gapBounds.
    std::vector<Cost> gapRelaxed, gapRoles;
    const auto boundGaps = [&] {
        const std::size_t gaps = result.upper.size() - 1;
        result.gapLower.assign(gaps, 0);
        result.gapProof.assign(gaps, GapProof::Open);
        result.gapMultipliers.assign(gaps, {});
        gapRelaxed.assign(gaps, 0);
        gapRoles.assign(gaps, 0);
        parallelFor(gaps, threads, [&](std::size_t i) {
            const Cost relaxed = relaxedAt(gapLevel(i));
            const Cost byRoles = rolesAt(gapLevel(i));
            gapRelaxed[i] = relaxed;
            gapRoles[i] = byRoles;
            result.gapLower[i] = std::max(relaxed, byRoles);
            if(relaxed >= result.upper[i].cost)
                result.gapProof[i] = GapProof::Relaxed;
            else if(byRoles >= result.upper[i].cost)
                result.gapProof[i] = GapProof::Roles;
        });
    };
    boundGaps();

    // 3. Open gaps (and an uncertified fastest point): the cheapest balanced
    // role configuration at the gap's level either reaches the achieved cost
    // (the gap closes) or, scheduled (scheduleRoles), may be a new achieved
    // point inside the gap. Repeat while points are found.
    struct Balanced
    {
        bool complete = false;
        Cost value = kInfCost;
        Cost lagrange = std::numeric_limits<Cost>::min(); ///< Lagrangian bound, when computed
        std::vector<Cost> multipliers;                     ///< and the multipliers that give it
        std::optional<std::pair<FrontPoint, Plan>> scheduled;
        // What ran, and against which cost (result.gapBounds).
        bool lagrangeRan = false, balancedRan = false;
        Cost lagrangeTarget = 0, balancedTarget = kInfCost;
        // For result.refinement.
        int lagrangeIterations = 0;
        bool timedOut = false, scheduleRan = false;
        double lagrangeSeconds = 0, balancedSeconds = 0, scheduleSeconds = 0;
    };
    std::map<Time, Balanced> cache;
    std::set<std::pair<Cost, Time>> searched, closedBySearch; // gaps by (cost of the left point, makespan of the right one)
    std::map<std::pair<Cost, Time>, GapBounds::Search> searches; // the searches that ran, by gap
    const auto balancedAt = [&](Time T) -> const Balanced& {
        return cache.at(T);
    };
    const auto refineUntil = std::chrono::steady_clock::now() +
                             std::chrono::duration_cast<std::chrono::steady_clock::duration>(std::chrono::duration<double>(options.refineSeconds));
    // After the gaps are recomputed, proofs already established for a gap's
    // level (cached bounds) or for its two ends (searches) apply again.
    const auto reapply = [&] {
        result.gapMultipliers.resize(result.gapProof.size());
        for(std::size_t i = 0; i < result.gapProof.size(); ++i)
        {
            if(result.gapProof[i] != GapProof::Open)
                continue;
            if(closedBySearch.contains({result.upper[i].cost, result.upper[i + 1].makespan}))
            {
                result.gapProof[i] = GapProof::Search;
                result.gapLower[i] = std::max(result.gapLower[i], result.upper[i].cost);
                continue;
            }
            const auto it = cache.find(gapLevel(i));
            if(it == cache.end())
                continue;
            const Balanced& b = it->second;
            if(b.lagrange > std::numeric_limits<Cost>::min())
                result.gapLower[i] = std::max(result.gapLower[i], b.lagrange);
            if(b.lagrange >= result.upper[i].cost)
            {
                result.gapProof[i] = GapProof::Lagrangian;
                result.gapMultipliers[i] = b.multipliers;
            }
            else if(b.complete)
            {
                result.gapLower[i] = std::max(result.gapLower[i], b.value);
                if(b.value >= result.upper[i].cost)
                    result.gapProof[i] = GapProof::Balanced;
            }
        }
    };
    const auto refine = [&] {
    // Its wall time, into result.refinement.seconds, however the loop ends.
    struct Timer
    {
        double& total;
        std::chrono::steady_clock::time_point start = std::chrono::steady_clock::now();
        ~Timer() { total += std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count(); }
    } timer{result.refinement.seconds};
    for(int round = 0; round < 64 && std::chrono::steady_clock::now() < refineUntil; ++round)
    {
        std::vector<Time> wanted;
        if(result.fastestLower < result.upper.front().makespan)
            wanted.push_back((result.upper.front().makespan - 1) / r.makespanPerLevel);
        for(std::size_t i = 0; i < result.gapProof.size(); ++i)
            if(result.gapProof[i] == GapProof::Open)
                wanted.push_back(gapLevel(i));
        std::ranges::sort(wanted);
        wanted.erase(std::unique(wanted.begin(), wanted.end()), wanted.end());
        std::erase_if(wanted, [&](Time T) { return cache.contains(T); });
        // At each level: the balanced program and, where it gives up, the
        // Lagrangian bound (switch balanced-first); off, the Lagrangian bound
        // first and the program where it falls short of the target.
        std::map<Time, Cost> target;
        for(std::size_t i = 0; i < result.gapProof.size(); ++i)
            if(result.gapProof[i] == GapProof::Open)
                target[gapLevel(i)] = std::max(target[gapLevel(i)], result.upper[i].cost);
        std::vector<Balanced> computed(wanted.size());
        parallelFor(wanted.size(), threads, [&](std::size_t k) {
            if(std::chrono::steady_clock::now() >= refineUntil)
                return; // out of time: the level stays incomplete
            const Time T = wanted[k];
            const auto it = target.find(T);
            Balanced& b = computed[k];
            // The Lagrangian bound against the gap's cost, with up to
            // `iterations` subgradient steps; true when it reaches the cost.
            constexpr int kIterations = 60;
            const auto lagrangian = [&](int iterations) {
                if(it == target.end())
                    return false;
                const auto lagrangeStart = std::chrono::steady_clock::now();
                LagrangianBound lagrange = lagrangianRoles(r, T, it->second, iterations);
                b.lagrangeSeconds += std::chrono::duration<double>(std::chrono::steady_clock::now() - lagrangeStart).count();
                b.lagrangeIterations += lagrange.iterations;
                b.lagrangeRan = true;
                b.lagrangeTarget = it->second;
                if(lagrange.value > b.lagrange)
                {
                    b.lagrange = lagrange.value;
                    b.multipliers = std::move(lagrange.multipliers);
                }
                return b.lagrange >= it->second;
            };
            // Bound on the planes still to come: the role relaxation per plane.
            const auto remaining = remainingPlanesBound(r, roles, T);
            std::optional<BalancedRoles> found;
            const auto balanced = [&] {
                const auto balancedStart = std::chrono::steady_clock::now();
                found.emplace(r, Gfill, T, options.roleStates, options.roleWork, it == target.end() ? kInfCost : it->second, &remaining, options.switches.roleDp,
                              refineUntil);
                b.balancedSeconds += std::chrono::duration<double>(std::chrono::steady_clock::now() - balancedStart).count();
                b.timedOut = found->timedOut();
                b.balancedRan = true;
                b.balancedTarget = it == target.end() ? kInfCost : it->second;
                b.complete = found->complete();
                b.value = found->value();
                return b.complete;
            };
            // Switch balanced-first: the balanced program first, and the
            // Lagrangian bound where it gives up. Off: the Lagrangian bound
            // first, and the program where it falls short of the gap's cost.
            if(options.switches.balancedFirst)
            {
                if(!balanced())
                {
                    if(std::chrono::steady_clock::now() < refineUntil)
                        lagrangian(kIterations);
                    return;
                }
            }
            else
            {
                if(lagrangian(kIterations))
                {
                    b.complete = false; // not the optimum, only a bound
                    return;
                }
                if(!balanced())
                    return;
            }
            const BalancedRoles& program = *found;
            if(!program.optimal() || isInf(b.value))
                return;
            const auto scheduleStart = std::chrono::steady_clock::now();
            b.scheduleRan = true;
            if(auto plan = scheduleRoles(instance, r, program.reconstruct()))
            {
                const PlanCheck check = checkPlan(instance, *plan);
                b.scheduled.emplace(FrontPoint{check.cost, check.makespan}, std::move(*plan));
            }
            b.scheduleSeconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - scheduleStart).count();
        });
        auto& rs = result.refinement;
        ++rs.rounds;
        for(const Balanced& b : computed)
        {
            rs.lagrangianRuns += b.lagrangeRan ? 1 : 0;
            rs.lagrangianIterations += static_cast<std::uint64_t>(b.lagrangeIterations);
            rs.balancedRuns += b.balancedRan ? 1 : 0;
            rs.balancedIncomplete += b.balancedRan && !b.complete ? 1 : 0;
            rs.balancedTimedOut += b.timedOut ? 1 : 0;
            rs.schedules += b.scheduleRan ? 1 : 0;
            rs.lagrangianSeconds += b.lagrangeSeconds;
            rs.balancedSeconds += b.balancedSeconds;
            rs.scheduleSeconds += b.scheduleSeconds;
        }
        for(std::size_t k = 0; k < wanted.size(); ++k)
            cache.emplace(wanted[k], std::move(computed[k]));
        stats.exactCalls += wanted.size();

        // New achieved points inside gaps, or faster than the fastest.
        bool added = false;
        const auto offer = [&](const Balanced& b, Time below) {
            if(b.scheduled && b.scheduled->first.makespan < below &&
               std::ranges::none_of(candidates, [&](const auto& c) { return c.first == b.scheduled->first; }))
            {
                candidates.push_back(*b.scheduled);
                added = true;
            }
        };
        if(result.fastestLower < result.upper.front().makespan)
        {
            const Balanced& b = balancedAt((result.upper.front().makespan - 1) / r.makespanPerLevel);
            if(b.complete && isInf(b.value))
            {
                result.fastestLower = result.upper.front().makespan;
                result.fastestProof = GapProof::Balanced;
            }
            else
                offer(b, result.upper.front().makespan);
        }
        result.gapMultipliers.resize(result.gapProof.size());
        for(std::size_t i = 0; i < result.gapProof.size(); ++i)
        {
            if(result.gapProof[i] != GapProof::Open)
                continue;
            const Balanced& b = balancedAt(gapLevel(i));
            if(b.lagrange > std::numeric_limits<Cost>::min())
                result.gapLower[i] = std::max(result.gapLower[i], b.lagrange);
            if(b.lagrange >= result.upper[i].cost)
            {
                result.gapProof[i] = GapProof::Lagrangian;
                result.gapMultipliers[i] = b.multipliers;
                continue;
            }
            if(!b.complete)
                continue;
            result.gapLower[i] = std::max(result.gapLower[i], b.value);
            if(b.value >= result.upper[i].cost)
                result.gapProof[i] = GapProof::Balanced;
            else
                offer(b, result.upper[i + 1].makespan);
        }
        // Last resort, when the bounds found no new point: the exact search over
        // role configurations (Corollary 5.6), gap by gap.
        if(!added)
        {
            std::vector<std::pair<std::size_t, Time>> todo; // (gap index or npos for the fastest point, level)
            constexpr std::size_t fastest = static_cast<std::size_t>(-1);
            if(result.fastestLower < result.upper.front().makespan)
                todo.emplace_back(fastest, (result.upper.front().makespan - 1) / r.makespanPerLevel);
            for(std::size_t i = 0; i < result.gapProof.size(); ++i)
                if(result.gapProof[i] == GapProof::Open && !searched.contains({result.upper[i].cost, result.upper[i + 1].makespan}))
                    todo.emplace_back(i, gapLevel(i));
            std::vector<GapSearch> outcomes(todo.size());
            std::vector<char> ran(todo.size(), 0);
            std::vector<double> searchSeconds(todo.size(), 0);
            parallelFor(todo.size(), threads, [&](std::size_t k) {
                if(std::chrono::steady_clock::now() >= refineUntil)
                {
                    outcomes[k].outcome = GapSearch::Outcome::Incomplete;
                    return;
                }
                ran[k] = 1;
                const auto [i, T] = todo[k];
                const Cost below = i == fastest ? kInfCost : result.upper[i].cost;
                const Time makespanBelow = i == fastest ? result.upper.front().makespan : result.upper[i + 1].makespan;
                const auto searchStart = std::chrono::steady_clock::now();
                outcomes[k] = searchGap(instance, r, Gfill, roles, T, below, makespanBelow, options.searchWork, refineUntil,
                                        options.switches.gapSearch, options.switches.scheduleSearch);
                searchSeconds[k] = std::chrono::duration<double>(std::chrono::steady_clock::now() - searchStart).count();
            });
            for(std::size_t k = 0; k < todo.size(); ++k)
            {
                result.refinement.searches += ran[k] ? 1 : 0;
                result.refinement.searchSeconds += searchSeconds[k];
            }
            for(std::size_t k = 0; k < todo.size(); ++k)
            {
                const auto i = todo[k].first;
                const GapSearch& g = outcomes[k];
                if(i != fastest)
                {
                    searched.insert({result.upper[i].cost, result.upper[i + 1].makespan});
                    if(ran[k])
                        searches[{result.upper[i].cost, result.upper[i + 1].makespan}] = {g.outcome, g.configurations};
                }
                if(g.outcome == GapSearch::Outcome::Found && std::ranges::none_of(candidates, [&](const auto& c) { return c.first == g.found->first; }))
                {
                    candidates.push_back(*g.found);
                    added = true;
                }
                else if(g.outcome == GapSearch::Outcome::Closed)
                {
                    if(i == fastest)
                    {
                        result.fastestLower = result.upper.front().makespan;
                        result.fastestProof = GapProof::Search;
                    }
                    else
                    {
                        result.gapProof[i] = GapProof::Search;
                        result.gapLower[i] = std::max(result.gapLower[i], result.upper[i].cost);
                        closedBySearch.insert({result.upper[i].cost, result.upper[i + 1].makespan});
                    }
                }
            }
            stats.exactCalls += todo.size();
        }
        if(!added)
            break;
        rebuildUpper();
        boundGaps();
        reapply();
        // Gaps closed by the balanced bound in an earlier round stay closed
        // when they are unchanged: the cache answers them at once next round.
    }
    };
    refine();

    // 3b. Run configurations (doc/theory/guarantees.md, Definition 7.5), for
    // t = p + 1 and a central table that violates (A1-NS): plans that may fly
    // between central cities, each built and simulated (runConfigurations),
    // kept when no achieved point weakly dominates them. They come after the
    // refinement, so the bracket is what it was whenever they add nothing; in
    // particular a front that was exact, hence the true front, is unchanged.
    // They add points only: every bound below is one of the bounds above.
    std::set<FrontPoint> runPoints, centralPoints;
    if(options.switches.runConfigs && runConfigurationsApply(instance))
    {
        auto& rs = result.run;
        rs.applied = true;
        RunConfigResult found = runConfigurations(instance, result.upper, RunConfigOptions{options.runWork});
        rs.timetables = found.evaluated;
        rs.complete = found.complete;
        rs.routeCities = found.routeCities;
        rs.rejected = found.rejected;
        for(RunPoint& point : found.points)
        {
            runPoints.insert(point.point);
            if(point.central)
                centralPoints.insert(point.point);
            candidates.emplace_back(point.point, std::move(point.plan));
        }
        if(!found.points.empty())
        {
            rebuildUpper();
            boundGaps();
            reapply();
            refine();
        }
    }

    // 4. The price bound (Proposition 3.8), under the hub triangles (T): for
    // the gaps that no bound holding for these central flights certifies, and
    // for the fastest point if neither those bounds nor the work bound do. The
    // prices are verified on the least table that (T) allows, as a checker
    // verifies them, so they read the central flights only through (T).
    // Per gap: the optimum of the linear program of the prices at the gap's level, where
    // one was solved to its end without closing the gap (the fractional optimum; floating
    // point). It only directs the search of the thread configurations below.
    std::vector<double> gapFraction;
    // Price proofs of an earlier pass, by (level, cost to reach; -1 for the fastest point), with
    // whether they are verified on listed central flights: a proof is a statement about the
    // plans within its level, so it holds whatever points were added since, and a second pass
    // states it again without searching (its searches share a work limit, and more gaps would
    // otherwise leave less of it to each).
    std::map<std::pair<Time, Cost>, std::pair<PriceProof, bool>> keptPrices;
    const auto prices = [&] {
    gapFraction.assign(result.gapProof.size(), 0.0);
    result.gapPrice.assign(result.gapProof.size(), std::nullopt);
    result.gapPriceCentral.assign(result.gapProof.size(), 0);
    result.fastestPrice.reset();
    result.fastestPriceCentral = false;
    result.priceCentral.clear();
    {
        // A second pass (after the thread configurations added points) states the
        // searches of the final gaps; the times of the passes add up.
        const double seconds = result.price.seconds, centralSeconds = result.price.centralSeconds;
        result.price = {};
        result.price.seconds = seconds;
        result.price.centralSeconds = centralSeconds;
    }
    if(options.switches.priceBound && !instance.symmetric())
    {
        const FlightAssumptions flights = checkFlights(instance);
        if(flights.hubTriangles)
        {
            const auto priceStart = std::chrono::steady_clock::now();
            auto& ps = result.price;
            ps.searched = true;
            const bool dominated = flights.schedDominated();
            const auto proved = [&](GapProof proof) { return proof == GapProof::Relaxed || (dominated && proof != GapProof::Open); };
            constexpr std::size_t fastest = static_cast<std::size_t>(-1);
            std::vector<std::size_t> targets;
            const Time first = result.upper.front().makespan;
            if(!(result.fastestLower == first && proved(result.fastestProof)) && !result.fastestByWork() && first > 0)
                targets.push_back(fastest);
            for(std::size_t i = 0; i < result.gapProof.size(); ++i)
                if(!proved(result.gapProof[i]))
                    targets.push_back(i);
            // Like the refinement above, a search does not start once
            // --refine-seconds has run out.
            std::vector<PriceSearch> found(targets.size());
            std::vector<char> late(targets.size(), 0);
            const auto levelOf = [&](std::size_t i) { return i == fastest ? first - 1 : result.upper[i + 1].makespan - 1; };
            const auto targetOf = [&](std::size_t i) { return i == fastest ? std::optional<Cost>{} : std::optional<Cost>{result.upper[i].cost}; };
            const auto keyOf = [&](std::size_t i) { return std::pair<Time, Cost>(levelOf(i), i == fastest ? Cost{-1} : result.upper[i].cost); };
            // First the linear programs of the prices, one after the other in the order of the
            // front: the program of a gap starts from the basis of the gap before it
            // (PricePrograms). They run on one thread whatever --threads is and read no clock
            // but the time limit above, so the same instance gives the same prices. Each may
            // use half of what remains of the instance's work limit.
            std::vector<char> programmed(targets.size(), 0);
            for(std::size_t k = 0; k < targets.size(); ++k)
                if(const auto it = keptPrices.find(keyOf(targets[k])); it != keptPrices.end())
                {
                    programmed[k] = 1;
                    if(!it->second.second)
                        found[k].proof = it->second.first;
                }
            if(options.switches.priceProgram)
            {
                PricePrograms programs(instance);
                std::uint64_t remaining = options.priceProgramWork;
                for(std::size_t k = 0; k < targets.size() && std::chrono::steady_clock::now() < refineUntil; ++k)
                {
                    if(programmed[k])
                        continue; // a proof of an earlier pass
                    PriceProgram program = programs.solve(levelOf(targets[k]), targetOf(targets[k]), remaining / 2);
                    remaining -= std::min(remaining, program.work);
                    PriceSearch& f = found[k];
                    programmed[k] = 1;
                    f.program = program.ran;
                    f.pivots = program.pivots;
                    f.evaluations = program.evaluations;
                    f.programFinished = program.finished;
                    f.byProgram = program.proof.has_value();
                    f.proof = std::move(program.proof);
                    if(program.optimum && targets[k] != fastest)
                        gapFraction[targets[k]] = std::max(gapFraction[targets[k]], *program.optimum);
                }
            }
            // Then the supergradient ascent, on the targets that the programs left without a verdict.
            PriceSearchOptions ascent;
            ascent.program = false;
            parallelFor(targets.size(), threads, [&](std::size_t k) {
                PriceSearch& f = found[k];
                if(f.proof || f.programFinished || keptPrices.contains(keyOf(targets[k])))
                    return;
                if(std::chrono::steady_clock::now() >= refineUntil)
                {
                    late[k] = !programmed[k];
                    return;
                }
                PriceSearch climbed = searchPrices(instance, levelOf(targets[k]), targetOf(targets[k]), ascent);
                f.iterations = climbed.iterations;
                f.evaluations += climbed.evaluations;
                f.skipped = climbed.skipped && !f.program;
                f.proof = std::move(climbed.proof);
            });
            for(std::size_t k = 0; k < targets.size(); ++k)
            {
                const std::size_t i = targets[k];
                PriceSearch& f = found[k];
                if(late[k])
                {
                    ++ps.outOfTime;
                    continue;
                }
                ps.iterations += static_cast<std::uint64_t>(f.iterations);
                ps.evaluations += static_cast<std::uint64_t>(f.evaluations);
                ps.pivots += static_cast<std::uint64_t>(f.pivots);
                ps.programSearches += f.program;
                ps.programCertified += f.byProgram;
                ps.programWithoutPrices += f.programFinished;
                ps.programUnfinished += f.program && !f.byProgram && !f.programFinished;
                if(i == fastest)
                {
                    ps.fastestTried = !f.skipped;
                    ps.fastestSkipped = f.skipped;
                    ps.fastestCertified = f.proof.has_value();
                    result.fastestPrice = std::move(f.proof);
                    continue;
                }
                ps.gapsTried += !f.skipped;
                ps.gapsSkipped += f.skipped;
                ps.gapsCertified += f.proof.has_value();
                result.gapPrice[i] = std::move(f.proof);
            }
            ps.seconds += std::chrono::duration<double>(std::chrono::steady_clock::now() - priceStart).count();

            // 5. The same bound on the instance's own central table, for what is still
            // uncertified (switch price-central). A walk bound of the table that lists some
            // central flights with their durations, and gives the others the least duration
            // that (T) allows, is a walk bound of every table under (T) that agrees with the
            // listed flights (Theorem 8.13): a certificate lists them, and its front is exact
            // for those tables. The programs run as above, on one thread and within a second
            // allotment of the work limit, and read no clock but the time limit.
            const std::vector<CentralEntry> table = centralTable(instance);
            const std::vector<PriceFlight> least = triLowerFlights(instance);
            // Nothing to gain when the instance's table is the least one.
            bool longer = false;
            {
                const std::vector<PriceFlight> own = listedFlights(instance, table);
                for(std::size_t k = 0; k < own.size(); ++k)
                    longer = longer || own[k].duration != least[k].duration;
            }
            std::vector<std::size_t> left;
            for(std::size_t k = 0; k < targets.size(); ++k)
                if(!late[k] && !found[k].proof && !found[k].skipped)
                    left.push_back(k);
            if(options.switches.priceCentral && options.switches.priceProgram && longer && !left.empty())
            {
                const auto centralStart = std::chrono::steady_clock::now();
                ps.centralSearched = true;
                ps.centralPairs = static_cast<int>(table.size());
                PricePrograms programs(instance, PriceSearchOptions{}, table);
                std::uint64_t remaining = options.priceProgramWork;
                struct Central
                {
                    std::size_t target;
                    PriceProof proof;
                };
                std::vector<Central> proofs;
                for(std::size_t k : left)
                {
                    const std::size_t i = targets[k];
                    if(const auto it = keptPrices.find(keyOf(i)); it != keptPrices.end())
                    {
                        proofs.push_back({i, it->second.first});
                        continue;
                    }
                    if(std::chrono::steady_clock::now() >= refineUntil)
                        continue;
                    PriceProgram program = programs.solve(levelOf(i), targetOf(i), remaining / 2);
                    remaining -= std::min(remaining, program.work);
                    if(program.optimum && i != fastest)
                        gapFraction[i] = std::max(gapFraction[i], *program.optimum);
                    ps.centralPivots += static_cast<std::uint64_t>(program.pivots);
                    ps.centralEvaluations += static_cast<std::uint64_t>(program.evaluations);
                    if(i == fastest)
                        ps.centralFastestTried = program.ran;
                    else
                        ps.centralGapsTried += program.ran;
                    if(program.proof)
                        proofs.push_back({i, std::move(*program.proof)});
                }
                // Prices found on the instance's table may verify on the least table as well (the
                // program of the least table had stopped at its work limit): such a bound assumes
                // nothing of the central flights, and is stated as the others (the kind `price`).
                {
                    std::vector<Central> onListed;
                    for(Central& c : proofs)
                    {
                        const bool costs = c.target != fastest;
                        ++ps.centralListEvaluations;
                        const PriceEvaluation e = evaluatePrice(instance, c.proof, costs);
                        if(!(e.verified && (costs ? e.bound >= *targetOf(c.target) : e.infeasible)))
                        {
                            onListed.push_back(std::move(c));
                            continue;
                        }
                        if(c.target == fastest)
                        {
                            ps.fastestCertified = true;
                            result.fastestPrice = std::move(c.proof);
                        }
                        else
                        {
                            ++ps.gapsCertified;
                            result.gapPrice[c.target] = std::move(c.proof);
                        }
                    }
                    proofs = std::move(onListed);
                }
                if(!proofs.empty())
                {
                    // The flights to list. Those the plans fly are listed whatever the bounds
                    // need. Of the others, a pair is dropped when every bound still verifies
                    // without it, pair after pair in their order, so that the certificate
                    // assumes no more of the table than its bounds use. An evaluation is exact
                    // and reads no clock; the search stops at its work limit and keeps the
                    // pairs it has not tried.
                    std::vector<Plan> flown;
                    for(const FrontPoint& point : result.upper)
                        for(const auto& c : candidates)
                            if(c.first == point)
                            {
                                flown.push_back(c.second);
                                break;
                            }
                    const std::vector<CentralEntry> byPlans = centralFlightsOf(instance, flown);
                    const auto verified = [&](const std::vector<CentralEntry>& listed) {
                        for(const Central& c : proofs)
                        {
                            ++ps.centralListEvaluations;
                            const bool costs = c.target != fastest;
                            const PriceEvaluation e = evaluatePrice(instance, c.proof, costs, listed);
                            if(!e.verified || !(costs ? e.bound >= *targetOf(c.target) : e.infeasible))
                                return false;
                        }
                        return true;
                    };
                    std::uint64_t perPass = 0;
                    for(const Central& c : proofs)
                        perPass += (static_cast<std::uint64_t>(c.proof.level) + 1) * least.size();
                    constexpr std::uint64_t kListWork = 400'000'000;
                    std::uint64_t listWork = 0;
                    std::vector<CentralEntry> listed = table;
                    for(const CentralEntry& e : table)
                    {
                        if(std::ranges::find(byPlans, e) != byPlans.end())
                            continue;
                        if(listWork + perPass > kListWork)
                            break;
                        listWork += perPass;
                        std::vector<CentralEntry> without;
                        for(const CentralEntry& other : listed)
                            if(other != e)
                                without.push_back(other);
                        if(verified(without))
                            listed = std::move(without);
                    }
                    // The bounds as the certificate will state them, on the flights it lists.
                    if(!verified(listed))
                        throw std::logic_error("solveBracket: a price bound of the instance's central table does not verify on the flights it lists");
                    if(listed.empty())
                        throw std::logic_error("solveBracket: a price bound that verifies on no listed flight was kept for the instance's table");
                    result.priceCentral = listed;
                    for(const CentralEntry& e : listed)
                        ps.centralListed += std::ranges::find(byPlans, e) == byPlans.end();
                    for(Central& c : proofs)
                        if(c.target == fastest)
                        {
                            ps.centralFastestCertified = true;
                            result.fastestPriceCentral = true;
                            result.fastestPrice = std::move(c.proof);
                        }
                        else
                        {
                            ++ps.centralGapsCertified;
                            result.gapPriceCentral[c.target] = 1;
                            result.gapPrice[c.target] = std::move(c.proof);
                        }
                }
                ps.centralSeconds += std::chrono::duration<double>(std::chrono::steady_clock::now() - centralStart).count();
            }
        }
    }
    };
    prices();

    // 6. Thread configurations (doc/theory/exact-front.md, Definition 5.23), for
    // t >= p + 2 and a central table that violates (A1-NS): plans that may fly
    // between central cities, searched where a better plan can still be (the
    // fastest point if no bound certifies it, and the gaps that no bound holding
    // for these central flights certifies), each built and simulated
    // (threadConfigurations). They come after every bound, so the bracket is
    // what it was whenever they add nothing; in particular a front that was
    // exact is unchanged. They add points only: if any is added, the bounds
    // above are computed again on the new gaps, and nothing else certifies.
    std::set<FrontPoint> threadPoints;
    if(options.switches.threadConfigs && threadConfigurationsApply(instance))
    {
        const auto threadStart = std::chrono::steady_clock::now();
        auto& ts = result.thread;
        ts.applied = true;
        const bool dominated = checkFlights(instance).schedDominated();
        const auto proved = [&](GapProof proof) { return proof == GapProof::Relaxed || (dominated && proof != GapProof::Open); };
        const Time first = result.upper.front().makespan;
        const bool fastestKnown = (result.fastestLower == first && proved(result.fastestProof)) || result.fastestByWork() || result.fastestPrice;
        ThreadConfigOptions search;
        search.work = options.threadWork;
        search.setWork = options.threadSetWork;
        // No plan is faster than these bounds: nothing is looked for below them.
        search.makespanFloor = std::max(result.work.bound, result.fastestRelaxed);
        if(proved(result.fastestProof))
            search.makespanFloor = std::max(search.makespanFloor, result.fastestLower);
        if(fastestKnown)
            search.makespanFloor = first;
        std::vector<ThreadTarget> targets;
        if(!fastestKnown && first > 0)
        {
            targets.push_back({first - 1, kInfCost, 0});
            ts.fastestTarget = true;
        }
        for(std::size_t i = 0; i < result.gapProof.size(); ++i)
            if(!proved(result.gapProof[i]) && !result.gapPrice[i])
            {
                // No plan of the gap is cheaper than lemma R's bound (than the bracket's, under
                // schedulable domination), nor than the fractional optimum of the prices.
                const Cost fraction = static_cast<Cost>(std::ceil(gapFraction[i] - 1e-6));
                targets.push_back({result.upper[i + 1].makespan - 1, result.upper[i].cost - 1,
                                   std::max(dominated ? result.gapLower[i] : gapRelaxed[i], fraction)});
                ++ts.gapTargets;
            }
        if(!targets.empty())
        {
            ts.searched = true;
            ThreadConfigResult found = threadConfigurations(instance, targets, search);
            ts.routeSets = found.routeSets;
            ts.timetables = found.timetables;
            ts.work = found.work;
            ts.complete = found.complete;
            ts.routeCities = found.routeCities;
            ts.setsCut = found.setsCut;
            ts.workCut = found.workCut;
            ts.rejected = found.rejected;
            for(ThreadPoint& point : found.points)
            {
                threadPoints.insert(point.point);
                if(point.central)
                    centralPoints.insert(point.point);
                candidates.emplace_back(point.point, std::move(point.plan));
            }
            if(!found.points.empty())
            {
                if(result.fastestPrice)
                    keptPrices[{first - 1, Cost{-1}}] = {*result.fastestPrice, result.fastestPriceCentral};
                for(std::size_t i = 0; i < result.gapPrice.size(); ++i)
                    if(result.gapPrice[i])
                        keptPrices[{result.upper[i + 1].makespan - 1, result.upper[i].cost}] = {*result.gapPrice[i], result.gapPriceCentral[i] != 0};
                rebuildUpper();
                boundGaps();
                reapply();
                refine();
                prices();
            }
        }
        ts.seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - threadStart).count();
    }

    result.openReason.assign(result.gapProof.size(), BracketResult::OpenReason::None);
    for(std::size_t i = 0; i < result.gapProof.size(); ++i)
        if(result.gapProof[i] == GapProof::Open && !result.gapPrice[i])
        {
            const auto it = cache.find(gapLevel(i));
            const bool complete = it != cache.end() && it->second.complete;
            result.openReason[i] = complete ? BracketResult::OpenReason::Unscheduled : BracketResult::OpenReason::Incomplete;
        }
    // The last boundGaps() ran on the final gaps; the cache and the searches
    // hold what the refinement computed at their levels.
    result.gapBounds.assign(result.gapProof.size(), {});
    for(std::size_t i = 0; i < result.gapProof.size(); ++i)
    {
        GapBounds& out = result.gapBounds[i];
        out.relaxed = gapRelaxed[i];
        out.roles = gapRoles[i];
        if(const auto it = cache.find(gapLevel(i)); it != cache.end())
        {
            const Balanced& b = it->second;
            if(b.lagrangeRan)
                out.lagrangian = GapBounds::Lagrangian{b.lagrangeTarget, b.lagrange == std::numeric_limits<Cost>::min() ? std::nullopt : std::optional<Cost>(b.lagrange)};
            if(b.balancedRan)
                out.balanced = GapBounds::Balanced{b.balancedTarget, b.complete, b.value,
                                                   b.scheduled ? std::optional<Time>(b.scheduled->first.makespan) : std::nullopt};
        }
        if(const auto it = searches.find({result.upper[i].cost, result.upper[i + 1].makespan}); it != searches.end())
            out.search = it->second;
    }
    for(const FrontPoint& point : result.upper)
    {
        result.runPoint.push_back(runPoints.contains(point));
        result.threadPoint.push_back(threadPoints.contains(point));
        result.centralFlights.push_back(centralPoints.contains(point));
    }
    if(options.plans)
        for(const FrontPoint& point : result.upper)
            for(const auto& c : candidates)
                if(c.first == point)
                {
                    result.plans.push_back(c.second);
                    break;
                }
    stats.secondsExact = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    return result;
}
} // namespace zeno
