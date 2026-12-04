// Unit tests of the run configurations (zeno/run_configs.hpp; doc/theory/guarantees.md,
// Definition 7.5): plans for t = p + 1 that may fly between central cities.
//
//  1. checkPlan with CentralLegs::Allow accepts a flight between two different central cities
//     of the table's duration and nothing more; with the default it rejects every such leg.
//  2. runConfigurations against an enumeration written here, which shares no code with the
//     library: every return route, every partition of its flights into ordered blocks, every
//     city for the crossings and for the planes without block. Same Pareto set, every plan
//     accepted by the simulator with exactly its point.
//  3. solveBracket against the front of all plans of the flow model (tests/run-configs/
//     flow-fronts.list, written by make_fixtures.py with CP-SAT): on these instances, within the
//     triangle inequality, the achieved points are that front; with the switch off they are
//     not always. Example 6.1 of guarantees.md and Example 5.10 of the theory note.
//  4. Certificates: a front whose plan flies between central cities gets a certificate that
//     lists those flights, and zeno::checkCertificate accepts it; mutants of it are rejected
//     (the block removed, an entry changed, below a listed assumption, out of order, twice; the
//     central leg lengthened; a passenger on two planes). `--dump FILE` writes the certificate
//     of Example 5.10, the base of lean/test/certificates/*/v2-central-*.cert.
#include <zeno/certificate.hpp>
#include <zeno/flights.hpp>
#include <zeno/ns.hpp>
#include <zeno/plan.hpp>
#include <zeno/run_configs.hpp>

#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace
{
int failures = 0;

void check(bool ok, const std::string& what)
{
    if(!ok && ++failures <= 20)
        std::cerr << "FAIL: " << what << "\n";
}

std::size_t at(int v) { return static_cast<std::size_t>(v); }

using Point = std::pair<zeno::Cost, zeno::Time>;
using Points = std::vector<Point>;

std::string show(const Points& points)
{
    std::string out;
    for(const auto& [c, m] : points)
        out += " (" + std::to_string(c) + ", " + std::to_string(m) + ")";
    return out;
}

std::string show(const zeno::Instance& in)
{
    std::ostringstream out;
    out << "n " << in.n() << " t " << in.t << " p " << in.p << " d";
    for(auto v : in.d)
        out << " " << v;
    out << " dbar";
    for(auto v : in.dbar)
        out << " " << v;
    out << " c";
    for(auto v : in.c)
        out << " " << v;
    out << " table";
    for(int i = 0; i < in.n(); ++i)
        for(int j = i + 1; j < in.n(); ++j)
            out << " " << in.centralFlight(i, j);
    return out.str();
}

/// The points not weakly dominated by another one, by increasing makespan.
Points pareto(Points points)
{
    std::ranges::sort(points, [](const Point& a, const Point& b) { return std::pair(a.second, a.first) < std::pair(b.second, b.first); });
    Points out;
    for(const Point& q : points)
        if(out.empty() || q.first < out.back().first)
            out.push_back(q);
    return out;
}

Points asPoints(const zeno::Front& front)
{
    Points out;
    for(const auto& q : front)
        out.emplace_back(q.cost, q.makespan);
    return out;
}

// --- The enumeration -----------------------------------------------------------------------------
//
// Locations: -1 is C_I, -2 is C_G, 0..n-1 the cities. A route is the list of its cities; its
// flight i goes from stop i to stop i + 1 of C_G, cities, C_I.

struct Brute
{
    const zeno::Instance& in;
    Points points;

    zeno::Time flight(int a, int b) const
    {
        if(a == -1)
            return in.d[at(b)];
        if(b == -1)
            return in.d[at(a)];
        if(a == -2)
            return in.dbar[at(b)];
        if(b == -2)
            return in.dbar[at(a)];
        return in.centralFlight(a, b);
    }

    /// The legs of a plane that flies the flights `block` of the route, as pairs of locations;
    /// `own[k]` tells which of its legs are flights of the route (and which flight).
    void legsOf(const std::vector<int>& stops, const std::vector<int>& block, int before, int after, std::vector<std::pair<int, int>>& legs,
                std::vector<int>& own) const
    {
        int here = -1;
        const auto go = [&](int to, int crossing) {
            if(here == to)
                return;
            if(here == -1 && to == -2)
            {
                legs.emplace_back(-1, crossing);
                own.push_back(-1);
                legs.emplace_back(crossing, -2);
                own.push_back(-1);
            }
            else
            {
                legs.emplace_back(here, to);
                own.push_back(-1);
            }
            here = to;
        };
        for(int i : block)
        {
            go(stops[at(i)], before);
            legs.emplace_back(stops[at(i)], stops[at(i + 1)]);
            own.push_back(i);
            here = stops[at(i + 1)];
        }
        go(-2, after);
    }

    /// The least makespan of a timetable, by raising the departures until nothing moves; -1 if
    /// they keep rising (no timetable).
    zeno::Time makespan(const std::vector<int>& stops, const std::vector<std::vector<int>>& blocks, int before, int after, zeno::Cost& cost) const
    {
        const int flights = static_cast<int>(stops.size()) - 1;
        std::vector<zeno::Time> depart(at(flights), 0);
        std::vector<std::vector<std::pair<int, int>>> legs(blocks.size());
        std::vector<std::vector<int>> own(blocks.size());
        cost = 0;
        for(std::size_t b = 0; b < blocks.size(); ++b)
        {
            legsOf(stops, blocks[b], before, after, legs[b], own[b]);
            for(const auto& [from, to] : legs[b])
                if(to >= 0)
                    cost += in.c[at(to)];
        }
        zeno::Time total = 0;
        for(const auto& plane : legs)
            for(const auto& [from, to] : plane)
                total += flight(from, to);
        zeno::Time latest = 0;
        for(int round = 0;; ++round)
        {
            bool moved = false;
            latest = 0;
            for(std::size_t b = 0; b < blocks.size(); ++b)
            {
                zeno::Time time = 0;
                for(std::size_t k = 0; k < legs[b].size(); ++k)
                {
                    if(own[b][k] >= 0)
                    {
                        if(depart[at(own[b][k])] < time)
                        {
                            depart[at(own[b][k])] = time;
                            moved = true;
                        }
                        time = depart[at(own[b][k])];
                    }
                    time += flight(legs[b][k].first, legs[b][k].second);
                }
                latest = std::max(latest, time);
            }
            // Flight i + 1 leaves no later than flight i arrives.
            for(int i = 0; i + 1 < flights; ++i)
            {
                const zeno::Time least = depart[at(i + 1)] - flight(stops[at(i)], stops[at(i + 1)]);
                if(depart[at(i)] < least)
                {
                    depart[at(i)] = least;
                    moved = true;
                }
            }
            if(!moved)
                return latest;
            // A departure of a timetable is at most the sum of all the legs.
            if(round > flights + 3 || latest > total * (flights + 2) + 1)
                return -1;
        }
    }

    void run()
    {
        const int n = in.n(), p = in.p;
        std::vector<int> cities(at(n));
        std::iota(cities.begin(), cities.end(), 0);
        // Every route: the ordered subsets of the cities.
        std::set<std::vector<int>> routes;
        std::vector<int> order = cities;
        do
            for(int k = 1; k <= n; ++k)
                routes.insert(std::vector<int>(order.begin(), order.begin() + k));
        while(std::ranges::next_permutation(order).found);
        for(const auto& route : routes)
        {
            std::vector<int> stops{-2};
            stops.insert(stops.end(), route.begin(), route.end());
            stops.push_back(-1);
            const int flights = static_cast<int>(route.size()) + 1;
            // Every partition into ordered blocks: a permutation of the flights cut into
            // consecutive pieces, kept when the first flights of the pieces increase.
            std::vector<int> perm(at(flights));
            std::iota(perm.begin(), perm.end(), 0);
            do
                for(int cuts = 0; cuts < (1 << (flights - 1)); ++cuts)
                {
                    std::vector<std::vector<int>> blocks{{perm[0]}};
                    for(int i = 1; i < flights; ++i)
                        if(cuts & (1 << (i - 1)))
                            blocks.push_back({perm[at(i)]});
                        else
                            blocks.back().push_back(perm[at(i)]);
                    bool canonical = static_cast<int>(blocks.size()) <= p;
                    for(std::size_t b = 1; b < blocks.size(); ++b)
                        canonical = canonical && blocks[b - 1].front() < blocks[b].front();
                    if(!canonical)
                        continue;
                    const int rest = p - static_cast<int>(blocks.size());
                    // Does a block need a crossing before the flight out of C_G, after the one into C_I?
                    bool needBefore = false, needAfter = false;
                    for(const auto& block : blocks)
                    {
                        for(std::size_t k = 0; k < block.size(); ++k)
                            needBefore = needBefore || (block[k] == 0 && (k == 0 || block[k - 1] == flights - 1));
                        needAfter = needAfter || block.back() == flights - 1;
                    }
                    for(int za = 0; za < (needBefore ? n : 1); ++za)
                        for(int zb = 0; zb < (needAfter ? n : 1); ++zb)
                        {
                            zeno::Cost cost = 0;
                            const zeno::Time m = makespan(stops, blocks, za, zb, cost);
                            if(m < 0)
                                continue;
                            if(rest == 0)
                                points.emplace_back(cost, m);
                            else
                                for(int x = 0; x < n; ++x)
                                    points.emplace_back(cost + rest * in.c[at(x)], std::max(m, in.d[at(x)] + in.dbar[at(x)]));
                        }
                }
            while(std::ranges::next_permutation(perm).found);
        }
        points = pareto(points);
    }
};

zeno::Instance randomInstance(std::mt19937& rng, int n, int p, int low, bool metric)
{
    const auto pick = [&](int a, int b) { return std::uniform_int_distribution<int>(a, b)(rng); };
    zeno::Instance in;
    in.p = p;
    in.t = p + 1;
    zeno::FlightTable table(at(n), std::vector<zeno::Time>(at(n), 0));
    if(metric)
    {
        // Points of the plane with the L1 distance: the triangle inequality holds.
        std::vector<std::pair<int, int>> at2;
        for(int i = 0; i < n + 2; ++i)
            at2.emplace_back(pick(0, 6), pick(0, 6));
        const auto dist = [&](int a, int b) {
            return std::max<zeno::Time>(low, std::abs(at2[at(a)].first - at2[at(b)].first) + std::abs(at2[at(a)].second - at2[at(b)].second));
        };
        for(int i = 0; i < n; ++i)
        {
            in.d.push_back(dist(n, i));
            in.dbar.push_back(dist(n + 1, i));
            for(int j = 0; j < n; ++j)
                if(i != j)
                    table[at(i)][at(j)] = dist(i, j);
        }
    }
    else
    {
        for(int i = 0; i < n; ++i)
        {
            in.d.push_back(pick(low, 6));
            in.dbar.push_back(pick(low, 6));
            for(int j = 0; j < i; ++j)
                table[at(i)][at(j)] = table[at(j)][at(i)] = pick(low, 8);
        }
    }
    for(int i = 0; i < n; ++i)
        in.c.push_back(pick(0, 9));
    in.central = table;
    return in;
}

/// Every plan of a result realises its point, with t passengers, and its flag says whether it
/// flies between central cities.
void checkPlans(const zeno::Instance& in, const zeno::RunConfigResult& result, const std::string& where)
{
    for(const zeno::RunPoint& q : result.points)
    {
        const zeno::PlanCheck sim = zeno::checkPlan(in, q.plan, zeno::CentralLegs::Allow);
        check(sim.ok && sim.cost == q.point.cost && sim.makespan == q.point.makespan, "the plan of a run configuration: " + sim.error + ": " + where);
        check(q.central == zeno::fliesCentral(q.plan, in.n()), "the central flag: " + where);
        check(q.central || zeno::checkPlan(in, q.plan).ok, "a plan without central flight passes the default simulator: " + where);
        check(!q.central || !zeno::checkPlan(in, q.plan).ok, "a plan with a central flight fails the default simulator: " + where);
        std::set<int> passengers;
        for(const auto& legs : q.plan.planes)
            for(const auto& leg : legs)
                if(leg.passenger >= 0)
                    passengers.insert(leg.passenger);
        check(static_cast<int>(passengers.size()) == in.t, "t passengers: " + where);
    }
}

// --- 1. The simulator --------------------------------------------------------------------------

void testSimulator()
{
    // Example 5.10: d = (1, 3), dbar = (3, 1), c = (6, 1), a central flight of 2, t = 3, p = 2.
    zeno::Instance in;
    in.d = {1, 3};
    in.dbar = {3, 1};
    in.c = {6, 1};
    in.t = 3;
    in.p = 2;
    in.central = zeno::FlightTable{{0, 2}, {2, 0}};
    // Its plan of makespan 8: the second plane leaves a passenger in city 2 and flies to city 1.
    zeno::Plan plan;
    plan.planes = {{{0, 1, 0, 1, 0}, {1, 0, 1, 2, -1}, {0, 2, 2, 5, 1}, {2, 3, 5, 6, 1}, {3, 2, 6, 7, -1}, {2, 3, 7, 8, 2}},
                   {{0, 2, 0, 3, 2}, {2, 1, 3, 5, -1}, {1, 3, 5, 8, 0}}};
    const zeno::PlanCheck allowed = zeno::checkPlan(in, plan, zeno::CentralLegs::Allow);
    check(allowed.ok && allowed.cost == 15 && allowed.makespan == 8, "Example 5.10: the plan of makespan 8: " + allowed.error);
    const zeno::PlanCheck rejected = zeno::checkPlan(in, plan);
    check(!rejected.ok && rejected.error == "plane 1 flies between two central cities", "the default simulator rejects a central flight: " + rejected.error);
    check(zeno::fliesCentral(plan, 2), "fliesCentral");
    // The central flight must last what the table says, and go somewhere.
    zeno::Plan shorter = plan;
    shorter.planes[1][1].arrive = 4;
    shorter.planes[1][2] = {1, 3, 4, 7, 0};
    check(!zeno::checkPlan(in, shorter, zeno::CentralLegs::Allow).ok, "a central flight of the wrong duration");
    zeno::Plan loop = plan;
    loop.planes[1].insert(loop.planes[1].begin() + 1, {2, 2, 3, 3, -1});
    const zeno::PlanCheck stays = zeno::checkPlan(in, loop, zeno::CentralLegs::Allow);
    check(!stays.ok && stays.error == "plane 1 flies from a central city to itself", "a flight from a city to itself: " + stays.error);
    zeno::Plan hubs = plan;
    hubs.planes[1] = {{0, 3, 0, 4, 2}};
    check(!zeno::checkPlan(in, hubs, zeno::CentralLegs::Allow).ok, "no flight between the hubs");
    // With another table the same plan is not a plan.
    zeno::Instance longer = in;
    longer.central = zeno::FlightTable{{0, 3}, {3, 0}};
    check(!zeno::checkPlan(longer, plan, zeno::CentralLegs::Allow).ok, "the plan depends on the table");
    // A passenger may ride a central flight.
    zeno::Plan ride;
    ride.planes = {{{0, 2, 0, 3, 0}, {2, 1, 3, 5, 0}, {1, 3, 5, 8, 0}}, {{0, 1, 0, 1, 1}, {1, 3, 1, 4, 1}, {3, 1, 4, 7, -1}, {1, 0, 7, 8, -1},
                                                                        {0, 1, 8, 9, 2}, {1, 3, 9, 12, 2}}};
    const zeno::PlanCheck rides = zeno::checkPlan(in, ride, zeno::CentralLegs::Allow);
    check(rides.ok && rides.makespan == 12 && rides.cost == 1 + 6 + 6 + 6 + 6, "a passenger on a central flight: " + rides.error);
    // Plans without central flight: the two modes agree.
    zeno::SolveOptions options;
    options.threads = 1;
    options.plans = true;
    options.switches.runConfigs = false;
    const zeno::BracketResult plain = zeno::solveBracket(in, options);
    for(std::size_t i = 0; i < plain.plans.size(); ++i)
    {
        const zeno::PlanCheck a = zeno::checkPlan(in, plain.plans[i]), b = zeno::checkPlan(in, plain.plans[i], zeno::CentralLegs::Allow);
        check(a.ok && b.ok && a.cost == b.cost && a.makespan == b.makespan && !zeno::fliesCentral(plain.plans[i], 2), "a plan without central flight");
    }
}

// --- 2. Against the enumeration ----------------------------------------------------------------

void testEnumeration()
{
    std::mt19937 rng(20261203);
    std::uint64_t compared = 0, plans = 0, central = 0, rejectedWithZeros = 0;
    for(int trial = 0; trial < 700; ++trial)
    {
        const int n = 1 + trial % 4, p = 1 + (trial / 4) % 4;
        const bool metric = trial % 3 == 0;
        const int low = trial % 7 == 6 ? 0 : 1; // some instances with flights of duration 0
        const zeno::Instance in = randomInstance(rng, n, p, low, metric);
        const std::string where = show(in);
        Brute brute{in, {}};
        brute.run();
        const zeno::RunConfigResult all = zeno::runConfigurations(in, {});
        checkPlans(in, all, where);
        check(all.complete && all.routeCities == n, "the enumeration is complete: " + where);
        Points got;
        for(const auto& q : all.points)
            got.emplace_back(q.point.cost, q.point.makespan);
        plans += all.points.size();
        for(const auto& q : all.points)
            central += q.central;
        if(low == 0)
        {
            // Times tie on flights of duration 0, and the simulator may then not follow a
            // passenger: such a plan is dropped and counted. What is returned is still sound.
            rejectedWithZeros += all.rejected;
            for(const Point& q : got)
                check(std::ranges::any_of(brute.points, [&](const Point& b) { return b.first <= q.first && b.second <= q.second; }),
                      "a point with flights of duration 0 is no better than the enumeration: " + where);
            if(all.rejected == 0)
                check(got == brute.points, "the Pareto set (durations from 0): " + where + ":" + show(got) + " against" + show(brute.points));
            continue;
        }
        check(all.rejected == 0, "no plan is rejected when every flight lasts at least 1: " + where);
        check(got == brute.points, "the Pareto set: " + where + ":" + show(got) + " against" + show(brute.points));
        ++compared;
        // Against known points: what no known point weakly dominates, of the joint Pareto set.
        zeno::Front known;
        if(!brute.points.empty())
        {
            const Point& anchor = brute.points[rng() % brute.points.size()];
            known.push_back({anchor.first + static_cast<int>(rng() % 3) - 1, anchor.second + static_cast<int>(rng() % 3) - 1});
            known.push_back({std::max<zeno::Cost>(known[0].cost - 2, 0), known[0].makespan + 3});
            if(known[1].cost >= known[0].cost)
                known.pop_back();
        }
        Points joint = brute.points, expected;
        for(const auto& q : known)
            joint.emplace_back(q.cost, q.makespan);
        for(const Point& q : pareto(joint))
            if(std::ranges::none_of(known, [&](const zeno::FrontPoint& k) { return k.cost <= q.first && k.makespan <= q.second; }))
                expected.push_back(q);
        const zeno::RunConfigResult some = zeno::runConfigurations(in, known);
        checkPlans(in, some, where);
        Points kept;
        for(const auto& q : some.points)
            kept.emplace_back(q.point.cost, q.point.makespan);
        check(kept == expected, "against known points: " + where + ":" + show(kept) + " against" + show(expected));
        check(some.evaluated <= all.evaluated, "known points prune: " + where);
        // A work limit cuts the enumeration, and what it returns is still made of plans.
        const zeno::RunConfigResult cut = zeno::runConfigurations(in, {}, zeno::RunConfigOptions{7});
        checkPlans(in, cut, where);
        check((!cut.complete || cut.evaluated == all.evaluated) && cut.evaluated <= 8 + all.evaluated / 2 && cut.routeCities <= n,
              "the work limit: " + where);
        for(const auto& q : cut.points)
            check(std::ranges::any_of(got, [&](const Point& b) { return b.first <= q.point.cost && b.second <= q.point.makespan; }),
                  "a cut enumeration is no better than the whole: " + where);
    }
    std::cerr << "enumeration: " << compared << " instances with flights of at least 1 compared, " << plans << " plans simulated, " << central
              << " with flights between central cities; " << rejectedWithZeros << " plans dropped on instances with flights of duration 0\n";
    check(compared >= 500 && central >= 100, "the enumeration test covers enough cases");
}

// --- 3. Against the flow model -----------------------------------------------------------------

struct Fixture
{
    zeno::Instance in;
    Points front;
};

std::vector<Fixture> readFixtures(const std::string& path)
{
    std::ifstream file(path);
    std::vector<Fixture> out;
    std::string line;
    while(std::getline(file, line))
    {
        if(line.empty() || line[0] == '#')
            continue;
        std::vector<std::vector<long long>> fields(1);
        std::istringstream words(line);
        std::string word;
        while(words >> word)
            if(word == "|")
                fields.emplace_back();
            else
                fields.back().push_back(std::stoll(word));
        if(fields.size() != 6 || fields[0].size() != 2)
            continue;
        Fixture f;
        const int n = static_cast<int>(fields[0][0]);
        f.in.p = static_cast<int>(fields[0][1]);
        f.in.t = f.in.p + 1;
        f.in.d.assign(fields[1].begin(), fields[1].end());
        f.in.dbar.assign(fields[2].begin(), fields[2].end());
        f.in.c.assign(fields[3].begin(), fields[3].end());
        zeno::FlightTable table(at(n), std::vector<zeno::Time>(at(n), 0));
        for(int i = 0; i < n; ++i)
            for(int j = 0; j < n; ++j)
                table[at(i)][at(j)] = fields[4][at(i * n + j)];
        f.in.central = table;
        for(std::size_t k = 0; k + 1 < fields[5].size(); k += 2)
            f.front.emplace_back(fields[5][k], fields[5][k + 1]);
        out.push_back(std::move(f));
    }
    return out;
}

/// Whether the bounds that hold for these flights certify the whole front: zeno's verdict
/// (runBracket in src/zeno/main.cpp).
bool certified(const zeno::Instance& in, const zeno::BracketResult& r)
{
    const bool dominated = zeno::checkFlights(in).schedDominated();
    const auto proved = [&](zeno::GapProof g) { return g == zeno::GapProof::Relaxed || g == zeno::GapProof::Odd || (dominated && g != zeno::GapProof::Open); };
    bool ok = (r.fastestLower == r.upper.front().makespan && proved(r.fastestProof)) || r.fastestByWork() || r.fastestPrice.has_value();
    for(std::size_t i = 0; i < r.gapProof.size(); ++i)
        ok = ok && (proved(r.gapProof[i]) || r.gapPrice[i].has_value());
    return ok;
}

void testBracket(const std::string& fixtures)
{
    const std::vector<Fixture> cases = readFixtures(fixtures);
    check(cases.size() >= 60, "the fixtures were read: " + fixtures);
    int applied = 0, improved = 0, wasTrue = 0, exactOn = 0, exactOff = 0, withCentral = 0, certificates = 0, withEntries = 0;
    for(const Fixture& f : cases)
    {
        const std::string where = show(f.in);
        // A fixture whose table satisfies (A1-NS) does not qualify: its front is that of the
        // plans without central flight, and nothing is enumerated.
        const bool applies = zeno::runConfigurationsApply(f.in);
        check(applies == !zeno::checkFlights(f.in).a1ns, "which fixtures qualify: " + where);
        applied += applies;
        zeno::SolveOptions options;
        options.threads = 1;
        options.plans = true;
        options.refineSeconds = 5;
        const zeno::BracketResult on = zeno::solveBracket(f.in, options);
        options.switches.runConfigs = false;
        const zeno::BracketResult off = zeno::solveBracket(f.in, options);
        // The achieved points are the front of all plans; without the run configurations they
        // are achieved, so the front weakly dominates them.
        check(asPoints(on.upper) == f.front, "the front of the flow model: " + where + ":" + show(asPoints(on.upper)) + " against" + show(f.front));
        for(const auto& q : off.upper)
            check(std::ranges::any_of(f.front, [&](const Point& b) { return b.first <= q.cost && b.second <= q.makespan; }),
                  "switch off: an achieved point is no better than the front: " + where);
        check(on.run.applied == applies && on.run.complete && on.run.rejected == 0 && !off.run.applied, "the statistics: " + where);
        check(std::ranges::none_of(off.runPoint, [](char c) { return c != 0; }) && !off.fliesCentral(), "switch off: no run configuration: " + where);
        const bool same = asPoints(off.upper) == f.front;
        wasTrue += same;
        improved += !same;
        // With the switch off the points were already the front: nothing is added.
        if(same)
            check(std::ranges::none_of(on.runPoint, [](char c) { return c != 0; }), "nothing is added to a front that was complete: " + where);
        // Every plan realises its point; the flags say which are run configurations.
        check(on.plans.size() == on.upper.size() && on.runPoint.size() == on.upper.size() && on.centralFlights.size() == on.upper.size(),
              "one plan and one flag per point: " + where);
        for(std::size_t i = 0; i < on.plans.size() && i < on.upper.size(); ++i)
        {
            const zeno::PlanCheck sim = zeno::checkPlan(f.in, on.plans[i], zeno::CentralLegs::Allow);
            check(sim.ok && sim.cost == on.upper[i].cost && sim.makespan == on.upper[i].makespan, "the plan of a point: " + sim.error + ": " + where);
            check((on.centralFlights[i] != 0) == zeno::fliesCentral(on.plans[i], f.in.n()), "the flag of a point: " + where);
            check(!on.centralFlights[i] || on.runPoint[i], "only run configurations fly between central cities: " + where);
        }
        // The run configurations add no bound: a front is certified only by the bounds that
        // hold for these flights, and a certified front is the true one in both modes.
        const bool certOn = certified(f.in, on), certOff = certified(f.in, off);
        exactOn += certOn;
        exactOff += certOff;
        check(!certOff || same, "switch off: a certified front is the front of all plans: " + where);
        check(!certOff || certOn, "a front certified without the run configurations stays certified: " + where);
        withCentral += on.fliesCentral();
        // Certificates: every front that the bounds close has one (the fixtures satisfy (T)), and
        // the checker accepts it. It lists central flights exactly when a plan flies one.
        check(certOn == (on.exact() && !zeno::noCertificateReason(f.in, on)) || !certOn, "a closed front has a certificate: " + where);
        if(certOn)
        {
            check(!zeno::noCertificateReason(f.in, on).has_value(), "no obstacle to the certificate: " + where);
            const zeno::Certificate made = zeno::makeBracketCertificate(f.in, on);
            check(made.central.empty() == !(on.fliesCentral() || on.usesPriceCentral()), "central flights are listed exactly when flown, or when a price bound is verified on them: " + where);
            for(const zeno::CentralEntry& e : zeno::centralFlightsOf(f.in, on.plans))
                check(std::ranges::find(made.central, e) != made.central.end(), "the flights flown are listed: " + where);
            for(const zeno::CentralEntry& e : made.central)
                check(e.i < e.j && e.duration == f.in.centralFlight(e.i, e.j), "an entry is the table's: " + where);
            std::stringstream text;
            zeno::writeCertificate(text, made);
            const zeno::Certificate read = zeno::readCertificate(text);
            check(read.central == made.central, "the central block is read back: " + where);
            const zeno::CertificateCheck verdict = zeno::checkCertificate(read);
            check(verdict.ok && verdict.centralFlights == made.central.size(),
                  "the certificate is accepted: " + where + (verdict.errors.empty() ? std::string() : ": " + verdict.errors[0]));
            ++certificates;
            withEntries += !made.central.empty();
        }
    }
    std::cerr << "flow model: " << cases.size() << " fronts, " << applied << " of instances that qualify; with the switch off " << wasTrue << " are the front of all plans and " << exactOff
              << " are certified; with it on all are that front, " << improved << " improved, " << exactOn << " certified, " << withCentral
              << " with a plan that flies between central cities, " << certificates << " certificates accepted, " << withEntries
              << " of them with central flights\n";
    check(certificates == exactOn && withEntries >= 10, "every certified front has an accepted certificate");
    check(improved >= 10, "the fixtures include fronts that central flights improve");
}

void testExamples(const char* dump)
{
    // Example 6.1 of guarantees.md: d = (1, 3, 5), dbar = (5, 6, 3), c = (9, 4, 1), central flights
    // 2, 5, 3; (t, p) = (3, 2). The front of all plans is (29, 15), (12, 16), (4, 18).
    zeno::Instance ex61;
    ex61.d = {1, 3, 5};
    ex61.dbar = {5, 6, 3};
    ex61.c = {9, 4, 1};
    ex61.t = 3;
    ex61.p = 2;
    ex61.central = zeno::FlightTable{{0, 2, 5}, {2, 0, 3}, {5, 3, 0}};
    zeno::SolveOptions options;
    options.threads = 1;
    options.plans = true;
    const zeno::BracketResult r61 = zeno::solveBracket(ex61, options);
    check(asPoints(r61.upper) == Points{{29, 15}, {12, 16}, {4, 18}}, "Example 6.1:" + show(asPoints(r61.upper)));
    // The fastest point (15) is above every bound verified on the least table that (T) allows; the
    // price bound on the instance's own central flights certifies it (switch price-central), and
    // the certificate then lists the flights it relies on.
    check(certified(ex61, r61) && r61.fastestPriceCentral && !r61.priceCentral.empty(),
          "Example 6.1: the fastest point (15) is certified by prices on the instance's central flights");
    {
        const zeno::Certificate cert61 = zeno::makeBracketCertificate(ex61, r61);
        const zeno::CertificateCheck verdict61 = zeno::checkCertificate(cert61);
        check(cert61.fastest == zeno::GapBound::PriceCentral && cert61.central == r61.priceCentral && verdict61.ok && verdict61.priceCentral >= 1,
              "Example 6.1: the certificate lists the central flights and is accepted");
    }
    options.switches.priceCentral = false;
    check(!certified(ex61, zeno::solveBracket(ex61, options)),
          "Example 6.1 without the price bound on the instance's flights: the fastest point (15) is above every bound, so the front stays a bracket");
    options.switches.priceCentral = true;
    options.switches.runConfigs = false;
    check(asPoints(zeno::solveBracket(ex61, options).upper) == Points{{12, 16}, {4, 18}}, "Example 6.1 without the run configurations");
    options.switches.runConfigs = true;

    // Where the run configurations do not apply.
    zeno::Instance other = ex61;
    other.t = 4;
    check(!zeno::runConfigurationsApply(other), "t = p + 2");
    other = ex61;
    other.t = 2;
    other.p = 1;
    check(!zeno::runConfigurationsApply(other), "one plane");
    other = ex61;
    other.central.reset();
    check(!zeno::runConfigurationsApply(other), "the default table satisfies (A1-NS)");
    other = ex61;
    other.dbar = other.d;
    check(!zeno::runConfigurationsApply(other), "symmetric durations");
    other = ex61;
    other.central = zeno::FlightTable{{0, 9, 9}, {9, 0, 9}, {9, 9, 0}};
    check(zeno::checkFlights(other).a1ns && !zeno::runConfigurationsApply(other), "a table under (A1-NS)");
    bool thrown = false;
    try
    {
        other = ex61;
        other.t = 5;
        (void)zeno::runConfigurations(other, {});
    }
    catch(const std::invalid_argument&)
    {
        thrown = true;
    }
    check(thrown, "runConfigurations needs t = p + 1");

    // Example 5.10: the plan of makespan 8 and cost 15. The work bound and prices certify the two
    // points, so the front is exact; no certificate can state the plan.
    zeno::Instance ex510;
    ex510.d = {1, 3};
    ex510.dbar = {3, 1};
    ex510.c = {6, 1};
    ex510.t = 3;
    ex510.p = 2;
    ex510.central = zeno::FlightTable{{0, 2}, {2, 0}};
    const zeno::BracketResult r = zeno::solveBracket(ex510, options);
    check(asPoints(r.upper) == Points{{15, 8}, {4, 10}}, "Example 5.10:" + show(asPoints(r.upper)));
    check(certified(ex510, r) && r.fastestByWork() && r.gapPrice.size() == 1 && r.gapPrice[0].has_value(), "Example 5.10: work bound and prices");
    check(r.fliesCentral() && r.runPoint == std::vector<char>{1, 0} && r.centralFlights == std::vector<char>{1, 0}, "Example 5.10: the flags");
    // Its certificate lists the central flight between the two cities, and is accepted.
    if(r.plans.size() == 2 && r.gapPrice.size() == 1 && r.gapPrice[0])
    {
        const zeno::Certificate made = zeno::makeBracketCertificate(ex510, r);
        check(made.central == std::vector<zeno::CentralEntry>{{0, 1, 2}} && made.assumptions == std::vector<std::string>{zeno::kHubTriangles},
              "Example 5.10: the certificate lists the flight 1 2 of duration 2, and T");
        std::stringstream out;
        zeno::writeCertificate(out, made);
        const std::string text = out.str();
        const auto verdict = [](const std::string& certificate) {
            std::stringstream in(certificate);
            try
            {
                return zeno::checkCertificate(zeno::readCertificate(in));
            }
            catch(const std::runtime_error& e)
            {
                zeno::CertificateCheck parse;
                parse.errors.push_back(e.what());
                return parse;
            }
        };
        check(verdict(text).ok, "Example 5.10: the certificate is accepted");
        // Mutants: each replaces one piece of text, and must be rejected for the stated reason.
        const auto mutant = [&](const std::string& from, const std::string& to, const std::string& reason, const std::string& what) {
            const auto at0 = text.find(from);
            check(at0 != std::string::npos, "the mutation applies: " + what);
            if(at0 == std::string::npos)
                return;
            std::string changed = text;
            changed.replace(at0, from.size(), to);
            const zeno::CertificateCheck v = verdict(changed);
            check(!v.ok && !v.errors.empty() && v.errors[0].find(reason) != std::string::npos,
                  what + ": rejected for the reason given" + (v.errors.empty() ? std::string(": accepted") : ": " + v.errors[0]));
        };
        mutant("central 1\n1 2 2\n", "", "flies between two central cities", "the central block removed");
        mutant("central 1\n1 2 2\n", "central 1\n1 2 3\n", "wrong duration", "the entry lengthened");
        mutant("central 1\n1 2 2\n", "central 1\n1 2 1\n", "below what the hub triangles (T) allow", "an entry below (T), which is listed");
        mutant("central 1\n1 2 2\n", "central 1\n2 1 2\n", "names two cities i < j", "an entry with its cities in the wrong order");
        mutant("central 1\n1 2 2\n", "central 2\n1 2 2\n1 2 2\n", "listed twice", "an entry listed twice");
        mutant("central 1\n1 2 2\n", "central 0\n", "at least one flight", "an empty central block");
        mutant("central 1\n1 2 2\n", "central 1\n1 3 2\n", "names city 3", "an entry with an unknown city");
        mutant("2 1 3 5 0\n", "2 1 3 6 0\n", "wrong duration", "the central leg lengthened");
        mutant("2 1 3 5 0\n", "2 1 3 5 1\n", "passenger", "a passenger on the legs of two planes at once");
        mutant("zeno-certificate 2", "zeno-certificate 1", "version 2", "a central block in version 1");
        mutant("fastest work", "fastest odd", "odd", "the odd bound with central flights");
        // A table that agrees with the entry but not with the plan's other legs is no concern of
        // the format; an entry that the plans do not use is allowed.
        zeno::Certificate extra = made;
        extra.instance.d = {1, 3};
        std::stringstream same;
        zeno::writeCertificate(same, extra);
        check(verdict(same.str()).ok, "the certificate does not depend on the solver's table");
        if(dump)
        {
            std::ofstream file(dump);
            file << text;
        }
    }
    // The same certificate without its central block, made by hand: rejected for its plan alone.
    if(r.plans.size() == 2 && r.gapPrice.size() == 1 && r.gapPrice[0])
    {
        zeno::Certificate forged;
        forged.version = 2;
        forged.instance = ex510;
        forged.assumptions = {zeno::kHubTriangles};
        forged.front = r.upper;
        forged.plans = r.plans;
        forged.gaps = {zeno::GapBound::Price};
        forged.multipliers = {{}};
        forged.fastest = zeno::GapBound::Work;
        forged.gapPrices = {*r.gapPrice[0]};
        std::stringstream text;
        zeno::writeCertificate(text, forged);
        const zeno::CertificateCheck verdict = zeno::checkCertificate(zeno::readCertificate(text));
        check(!verdict.ok && verdict.errors.size() == 1 && verdict.errors[0].find("flies between two central cities") != std::string::npos,
              "without its central block the plan is rejected, and nothing else of that certificate" +
                  (verdict.errors.empty() ? std::string() : ": " + verdict.errors[0]));
    }
    // What is left without certificate: the work bound of a table that violates (T). The bounds
    // close (here on one point), and the front is not reported as exact.
    zeno::Instance shortcut;
    shortcut.d = {1, 9};
    shortcut.dbar = {9, 1};
    shortcut.c = {1, 1};
    shortcut.t = 2;
    shortcut.p = 2;
    shortcut.central = zeno::FlightTable{{0, 1}, {1, 0}};
    const zeno::BracketResult rs = zeno::solveBracket(shortcut, options);
    if(rs.exact() && rs.fastestByWork() && rs.fastestLower != rs.upper.front().makespan)
        check(zeno::noCertificateReason(shortcut, rs).has_value(), "the work bound of a table that violates (T) has no certificate");
}
} // namespace

int main(int argc, char** argv)
{
    const char* dump = argc == 4 && std::string(argv[2]) == "--dump" ? argv[3] : nullptr;
    if(argc != 2 && !dump)
    {
        std::cerr << "usage: ut-run-configs FIXTURES [--dump CERTIFICATE]\n";
        return 2;
    }
    testSimulator();
    testEnumeration();
    testBracket(argv[1]);
    testExamples(dump);
    if(failures)
    {
        std::cerr << failures << " failure(s)\n";
        return EXIT_FAILURE;
    }
    std::cout << "ut-run-configs: ok\n";
    return EXIT_SUCCESS;
}
