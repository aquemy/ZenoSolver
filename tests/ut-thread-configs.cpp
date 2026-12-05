// Unit tests of the thread configurations (zeno/thread_configs.hpp; doc/theory/exact-front.md,
// Definition 5.23): plans for t = p + r, r >= 1, that may fly between central cities.
//
//  1. threadConfigurations against an enumeration written here, which shares no code with the
//     library: every multiset of r return routes, every partition of their flights into ordered
//     blocks, every city for every connection and for the planes without block, the makespan by
//     raising the departures. Same Pareto set on the whole plane; inside a target, with floors,
//     with a work limit; every plan accepted by the simulator with exactly its point; two runs
//     give the same result.
//  2. For r = 1, the same Pareto set as runConfigurations (zeno/run_configs.hpp).
//  3. solveBracket against the front of all plans of the flow model (tests/thread-configs/
//     flow-fronts.list, written by make_fixtures.py with CP-SAT), t = p + 2 and t = p + 3 within
//     the triangle inequality: no achieved point is better than that front; where the search
//     finished, the achieved points are that front; with the switch off they are not always, and
//     nothing else changes. The search adds no bound: a front certified with the switch off has
//     the same points with it on.
//  4. Certificates: a certified front whose plan is a thread configuration with a central flight
//     gets a certificate that lists those flights, and zeno::checkCertificate accepts it; mutants
//     are rejected (the block removed, a flown entry removed or lengthened, a central leg
//     lengthened, the point of a thread configuration made cheaper or faster).
//  5. Where the search applies, and the switch.
#include <zeno/certificate.hpp>
#include <zeno/flights.hpp>
#include <zeno/ns.hpp>
#include <zeno/plan.hpp>
#include <zeno/run_configs.hpp>
#include <zeno/thread_configs.hpp>

#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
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

constexpr zeno::Time kWholeMakespan = 1'000'000;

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

Points asPoints(const zeno::ThreadConfigResult& result)
{
    Points out;
    for(const auto& q : result.points)
        out.emplace_back(q.point.cost, q.point.makespan);
    return out;
}

bool weaklyDominated(const Points& by, const Point& q)
{
    return std::ranges::any_of(by, [&](const Point& b) { return b.first <= q.first && b.second <= q.second; });
}

// --- The enumeration -----------------------------------------------------------------------------
//
// Locations: -1 is C_I, -2 is C_G, 0..n-1 the cities. A flight of a route is a pair of locations;
// flight f + 1 follows flight f on its route unless f ends in C_I.

struct Brute
{
    const zeno::Instance& in;
    int r;
    Points points;
    std::uint64_t configurations = 0;

    std::vector<std::pair<int, int>> flights;
    std::vector<std::vector<int>> blocks;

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

    /// The legs of every plane with a block, the connections on the cities `cities` (in the
    /// order met); `own` tells which legs are flights of the routes. Returns the connections met.
    int legsOf(const std::vector<int>& cities, std::vector<std::vector<std::pair<int, int>>>& legs, std::vector<std::vector<int>>& own) const
    {
        int met = 0;
        legs.assign(blocks.size(), {});
        own.assign(blocks.size(), {});
        for(std::size_t b = 0; b < blocks.size(); ++b)
        {
            int here = -1;
            const auto go = [&](int to) {
                if(here == to)
                    return;
                if(here == -1 && to == -2)
                {
                    const int z = met < static_cast<int>(cities.size()) ? cities[at(met)] : 0;
                    ++met;
                    legs[b].emplace_back(-1, z);
                    own[b].push_back(-1);
                    legs[b].emplace_back(z, -2);
                    own[b].push_back(-1);
                }
                else
                {
                    legs[b].emplace_back(here, to);
                    own[b].push_back(-1);
                }
                here = to;
            };
            for(int f : blocks[b])
            {
                go(flights[at(f)].first);
                legs[b].push_back(flights[at(f)]);
                own[b].push_back(f);
                here = flights[at(f)].second;
            }
            go(-2);
        }
        return met;
    }

    /// The least latest arrival of a timetable, by raising the departures until nothing moves;
    /// -1 if they keep rising (no timetable).
    zeno::Time makespan(const std::vector<std::vector<std::pair<int, int>>>& legs, const std::vector<std::vector<int>>& own) const
    {
        const int count = static_cast<int>(flights.size());
        std::vector<zeno::Time> depart(at(count), 0);
        zeno::Time latest = 0;
        for(int round = 0;; ++round)
        {
            bool moved = false;
            latest = 0;
            for(std::size_t b = 0; b < legs.size(); ++b)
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
            // On a route, the next flight leaves no later than this one arrives.
            for(int f = 0; f + 1 < count; ++f)
            {
                if(flights[at(f)].second == -1)
                    continue;
                const zeno::Time least = depart[at(f + 1)] - flight(flights[at(f)].first, flights[at(f)].second);
                if(depart[at(f)] < least)
                {
                    depart[at(f)] = least;
                    moved = true;
                }
            }
            if(!moved)
                return latest;
            if(round > count + 3)
                return -1;
        }
    }

    void evaluate()
    {
        const int n = in.n(), rest = in.p - static_cast<int>(blocks.size());
        std::vector<std::vector<std::pair<int, int>>> legs;
        std::vector<std::vector<int>> own;
        const int connections = legsOf({}, legs, own);
        std::vector<int> cities(at(connections), 0);
        while(true)
        {
            legsOf(cities, legs, own);
            const zeno::Time m = makespan(legs, own);
            if(m >= 0)
            {
                ++configurations;
                zeno::Cost cost = 0;
                for(const auto& plane : legs)
                    for(const auto& [from, to] : plane)
                        if(to >= 0)
                            cost += in.c[at(to)];
                if(rest == 0)
                    points.emplace_back(cost, m);
                else
                    for(int x = 0; x < n; ++x)
                        points.emplace_back(cost + rest * in.c[at(x)], std::max(m, in.d[at(x)] + in.dbar[at(x)]));
            }
            int k = 0;
            while(k < connections && ++cities[at(k)] == n)
                cities[at(k++)] = 0;
            if(k == connections)
                break;
        }
    }

    /// Every set of at most p ordered lists of the flights: flight f at every place of every
    /// list, or alone in a new one.
    void place(int f)
    {
        if(f == static_cast<int>(flights.size()))
        {
            evaluate();
            return;
        }
        for(std::size_t b = 0; b < blocks.size(); ++b)
            for(std::size_t pos = 0; pos <= blocks[b].size(); ++pos)
            {
                blocks[b].insert(blocks[b].begin() + static_cast<std::ptrdiff_t>(pos), f);
                place(f + 1);
                blocks[b].erase(blocks[b].begin() + static_cast<std::ptrdiff_t>(pos));
            }
        if(static_cast<int>(blocks.size()) < in.p)
        {
            blocks.push_back({f});
            place(f + 1);
            blocks.pop_back();
        }
    }

    void run()
    {
        const int n = in.n();
        // Every route: the ordered subsets of the cities.
        std::set<std::vector<int>> found;
        std::vector<int> order(at(n));
        for(int i = 0; i < n; ++i)
            order[at(i)] = i;
        do
            for(int k = 1; k <= n; ++k)
                found.insert(std::vector<int>(order.begin(), order.begin() + k));
        while(std::ranges::next_permutation(order).found);
        const std::vector<std::vector<int>> routes(found.begin(), found.end());
        // Every multiset of r routes.
        std::vector<std::size_t> chosen(at(r), 0);
        while(true)
        {
            flights.clear();
            for(std::size_t k : chosen)
            {
                int here = -2;
                for(int y : routes[k])
                {
                    flights.emplace_back(here, y);
                    here = y;
                }
                flights.emplace_back(here, -1);
            }
            blocks.clear();
            place(0);
            int k = r - 1;
            while(k >= 0 && chosen[at(k)] + 1 == routes.size())
                --k;
            if(k < 0)
                break;
            const std::size_t next = chosen[at(k)] + 1;
            for(int j = k; j < r; ++j)
                chosen[at(j)] = next;
        }
        points = pareto(points);
    }
};

zeno::Instance randomInstance(std::mt19937& rng, int n, int p, int r, int low, bool metric)
{
    const auto pick = [&](int a, int b) { return std::uniform_int_distribution<int>(a, b)(rng); };
    zeno::Instance in;
    in.p = p;
    in.t = p + r;
    zeno::FlightTable table(at(n), std::vector<zeno::Time>(at(n), 0));
    if(metric && pick(0, 1) == 0)
    {
        // Cities on a line between the hubs: every pair with different places is crossed, and the
        // central flights are as short as the triangle inequality allows.
        const int length = pick(4, 9);
        std::vector<int> place;
        for(int i = 0; i < n; ++i)
            place.push_back(pick(1, length - 1));
        for(int i = 0; i < n; ++i)
        {
            in.d.push_back(std::max(low, place[at(i)]));
            in.dbar.push_back(std::max(low, length - place[at(i)]));
            for(int j = 0; j < n; ++j)
                if(i != j)
                    table[at(i)][at(j)] = std::max(low, std::abs(place[at(i)] - place[at(j)]));
        }
    }
    else if(metric)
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
void checkPlans(const zeno::Instance& in, const zeno::ThreadConfigResult& result, const std::string& where)
{
    for(std::size_t i = 0; i < result.points.size(); ++i)
    {
        const zeno::ThreadPoint& q = result.points[i];
        const zeno::PlanCheck sim = zeno::checkPlan(in, q.plan, zeno::CentralLegs::Allow);
        check(sim.ok && sim.cost == q.point.cost && sim.makespan == q.point.makespan, "the plan of a thread configuration: " + sim.error + ": " + where);
        check(q.central == zeno::fliesCentral(q.plan, in.n()), "the central flag: " + where);
        check(q.central || zeno::checkPlan(in, q.plan).ok, "a plan without central flight passes the default simulator: " + where);
        check(static_cast<int>(q.plan.planes.size()) == in.p, "p planes: " + where);
        std::set<int> passengers;
        for(const auto& legs : q.plan.planes)
            for(const auto& leg : legs)
                if(leg.passenger >= 0)
                    passengers.insert(leg.passenger);
        check(static_cast<int>(passengers.size()) == in.t, "t passengers: " + where);
        check(i == 0 || (result.points[i - 1].point.makespan < q.point.makespan && result.points[i - 1].point.cost > q.point.cost),
              "the points are a Pareto set by increasing makespan: " + where);
    }
}

zeno::ThreadConfigOptions unlimited()
{
    zeno::ThreadConfigOptions options;
    options.work = std::uint64_t{1} << 60;
    options.setWork = 0;
    return options;
}

const std::vector<zeno::ThreadTarget> kWhole{{kWholeMakespan, zeno::kInfCost, 0}};

// --- 1. Against the enumeration ----------------------------------------------------------------

void testEnumeration()
{
    std::mt19937 rng(20261204);
    std::uint64_t compared = 0, plans = 0, central = 0, rejectedWithZeros = 0, configurations = 0, limited = 0;
    // (n, p, r) small enough for the enumeration: at most 9 flights.
    struct Size
    {
        int n, p, r, count;
    };
    const std::vector<Size> sizes{{1, 1, 2, 4}, {1, 2, 2, 4}, {1, 3, 2, 4}, {1, 2, 3, 4},  {1, 3, 3, 4},  {1, 2, 4, 1},
                                  {2, 1, 2, 30}, {2, 2, 2, 60}, {2, 3, 2, 60}, {2, 4, 2, 30}, {2, 1, 3, 3}};
    int trial = 0;
    for(const Size& size : sizes)
        for(int k = 0; k < size.count; ++k, ++trial)
        {
            const bool metric = trial % 3 == 0;
            const int low = trial % 7 == 6 ? 0 : 1; // some instances with flights of duration 0
            const zeno::Instance in = randomInstance(rng, size.n, size.p, size.r, low, metric);
            const std::string where = show(in);
            Brute brute{in, size.r, {}, 0, {}, {}};
            brute.run();
            configurations += brute.configurations;
            const zeno::ThreadConfigResult all = zeno::threadConfigurations(in, kWhole, unlimited());
            checkPlans(in, all, where);
            check(all.complete && all.routeCities == size.n * size.r && all.setsCut == 0 && !all.workCut, "the search is complete: " + where);
            const Points got = asPoints(all);
            plans += all.points.size();
            for(const auto& q : all.points)
                central += q.central;
            // Two runs are the same run.
            const zeno::ThreadConfigResult again = zeno::threadConfigurations(in, kWhole, unlimited());
            check(asPoints(again) == got && again.work == all.work && again.timetables == all.timetables && again.routeSets == all.routeSets,
                  "the search is deterministic: " + where);
            if(low == 0)
            {
                // Times tie on flights of duration 0, and the simulator may then not follow a
                // passenger: such a plan is dropped and counted. What is returned is still sound.
                rejectedWithZeros += all.rejected;
                for(const Point& q : got)
                    check(weaklyDominated(brute.points, q), "a point with flights of duration 0 is no better than the enumeration: " + where);
                if(all.rejected == 0)
                    check(got == brute.points, "the Pareto set (durations from 0): " + where + ":" + show(got) + " against" + show(brute.points));
                continue;
            }
            check(all.rejected == 0, "no plan is rejected when every flight lasts at least 1: " + where);
            check(got == brute.points, "the Pareto set: " + where + ":" + show(got) + " against" + show(brute.points));
            ++compared;
            if(brute.points.empty())
                continue;
            // Inside a target: the Pareto set of the points of the target.
            const Point& anchor = brute.points[rng() % brute.points.size()];
            const zeno::ThreadTarget corner{anchor.second + static_cast<int>(rng() % 4) - 1, anchor.first + static_cast<int>(rng() % 4) - 1, 0};
            const zeno::ThreadTarget fast{brute.points.front().second + static_cast<int>(rng() % 2), zeno::kInfCost, 0};
            Points expected;
            for(const Point& q : brute.points)
                if((q.second <= corner.makespan && q.first <= corner.cost) || q.second <= fast.makespan)
                    expected.push_back(q);
            const zeno::ThreadConfigResult some = zeno::threadConfigurations(in, {corner, fast}, unlimited());
            checkPlans(in, some, where);
            check(asPoints(some) == expected, "inside two targets: " + where + ":" + show(asPoints(some)) + " against" + show(expected));
            check(some.work <= all.work, "targets prune: " + where);
            // True floors lose nothing.
            if(!expected.empty())
            {
                zeno::ThreadConfigOptions floors = unlimited();
                floors.makespanFloor = brute.points.front().second;
                zeno::ThreadTarget low1 = corner, low2 = fast;
                low1.costFloor = low2.costFloor = brute.points.back().first;
                const zeno::ThreadConfigResult floored = zeno::threadConfigurations(in, {low1, low2}, floors);
                check(asPoints(floored) == expected && floored.work <= some.work, "true floors lose nothing: " + where);
                // A floor above every target: nothing is looked for.
                floors.makespanFloor = kWholeMakespan;
                check(zeno::threadConfigurations(in, {low1, low2}, floors).points.empty(), "nothing is looked for below the floor: " + where);
            }
            // Work limits cut the search, and what it returns is still made of plans.
            zeno::ThreadConfigOptions cut;
            cut.work = 5 + rng() % 200;
            cut.setWork = 1 + rng() % 50;
            const zeno::ThreadConfigResult less = zeno::threadConfigurations(in, kWhole, cut);
            checkPlans(in, less, where);
            limited += !less.complete;
            check(less.work <= cut.work + 1 && less.routeCities <= size.n * size.r, "the work limit: " + where);
            check(less.complete == (!less.workCut && less.setsCut == 0), "complete means no cut: " + where);
            if(less.complete)
                check(asPoints(less) == got, "a search that finished within its limits is the whole: " + where);
            for(const Point& q : asPoints(less))
                check(weaklyDominated(got, q), "a cut search is no better than the whole: " + where);
        }
    std::cerr << "enumeration: " << compared << " instances with flights of at least 1 compared (" << configurations
              << " configurations enumerated), " << plans << " plans simulated, " << central << " with flights between central cities; " << limited
              << " searches cut by a small work limit; " << rejectedWithZeros << " plans dropped on instances with flights of duration 0\n";
    check(compared >= 150 && central >= 3 && limited >= 100, "the enumeration test covers enough cases");
}

// --- 2. r = 1: the run configurations ------------------------------------------------------------

void testRunConfigurations()
{
    std::mt19937 rng(20261205);
    int compared = 0;
    for(int trial = 0; trial < 300; ++trial)
    {
        const int n = 1 + trial % 4, p = 1 + (trial / 4) % 4;
        const zeno::Instance in = randomInstance(rng, n, p, 1, 1, trial % 3 == 0);
        const std::string where = show(in);
        const zeno::RunConfigResult runs = zeno::runConfigurations(in, {});
        const zeno::ThreadConfigResult threads = zeno::threadConfigurations(in, kWhole, unlimited());
        checkPlans(in, threads, where);
        Points expected;
        for(const auto& q : runs.points)
            expected.emplace_back(q.point.cost, q.point.makespan);
        check(runs.complete && threads.complete && threads.rejected == 0, "both enumerations are complete: " + where);
        check(asPoints(threads) == expected, "r = 1: the run configurations: " + where + ":" + show(asPoints(threads)) + " against" + show(expected));
        ++compared;
    }
    std::cerr << "r = 1: " << compared << " instances, the Pareto set of runConfigurations\n";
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
        if(fields.size() != 6 || fields[0].size() != 3)
            continue;
        Fixture f;
        const int n = static_cast<int>(fields[0][0]);
        f.in.p = static_cast<int>(fields[0][1]);
        f.in.t = static_cast<int>(fields[0][2]);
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

zeno::CertificateCheck verdictOf(const zeno::Certificate& certificate)
{
    std::stringstream text;
    zeno::writeCertificate(text, certificate);
    try
    {
        return zeno::checkCertificate(zeno::readCertificate(text));
    }
    catch(const std::runtime_error& e)
    {
        zeno::CertificateCheck parse;
        parse.errors.push_back(e.what());
        return parse;
    }
}

void testBracket(const std::string& fixtures)
{
    const std::vector<Fixture> cases = readFixtures(fixtures);
    check(cases.size() >= 60, "the fixtures were read: " + fixtures);
    int applied = 0, searched = 0, complete = 0, improved = 0, wasTrue = 0, isTrue = 0, exactOn = 0, exactOff = 0, withCentral = 0, certificates = 0,
        withEntries = 0, mutants = 0, family = 0;
    for(const Fixture& f : cases)
    {
        const std::string where = show(f.in);
        const zeno::FlightAssumptions flights = zeno::checkFlights(f.in);
        check(flights.triangle, "the fixtures satisfy the triangle inequality: " + where);
        const bool applies = zeno::threadConfigurationsApply(f.in);
        check(applies == !flights.a1ns && !zeno::runConfigurationsApply(f.in), "which fixtures qualify: " + where);
        applied += applies;
        zeno::SolveOptions options;
        options.threads = 1;
        options.plans = true;
        options.refineSeconds = 5;
        const zeno::BracketResult on = zeno::solveBracket(f.in, options);
        options.switches.threadConfigs = false;
        const zeno::BracketResult off = zeno::solveBracket(f.in, options);
        // Achieved points: the front of all plans weakly dominates them, in both modes.
        for(const auto& q : on.upper)
            check(weaklyDominated(f.front, {q.cost, q.makespan}), "an achieved point is no better than the front: " + where);
        for(const auto& q : off.upper)
            check(weaklyDominated(f.front, {q.cost, q.makespan}), "switch off: an achieved point is no better than the front: " + where);
        // And the points with the switch on weakly dominate those without.
        for(const auto& q : off.upper)
            check(weaklyDominated(asPoints(on.upper), {q.cost, q.makespan}), "the switch only adds points: " + where);
        const bool same = asPoints(off.upper) == f.front, now = asPoints(on.upper) == f.front;
        wasTrue += same;
        isTrue += now;
        improved += asPoints(on.upper) != asPoints(off.upper);
        check(!same || now, "a front that was complete stays as it is: " + where);
        const auto& ts = on.thread;
        check(ts.applied == applies && ts.rejected == 0 && !off.thread.applied && !off.thread.searched, "the statistics: " + where);
        check(std::ranges::none_of(off.threadPoint, [](char c) { return c != 0; }) && !off.fliesCentral(), "switch off: no thread configuration: " + where);
        searched += ts.searched;
        complete += ts.searched && ts.complete;
        // The search looks only where something is uncertified, and adds no bound.
        const bool certOn = certified(f.in, on), certOff = certified(f.in, off);
        exactOn += certOn;
        exactOff += certOff;
        check(ts.searched == (applies && !certOff), "the search runs exactly when something was uncertified: " + where);
        check(!certOff || (same && asPoints(on.upper) == asPoints(off.upper) && certOn), "a certified front is the front of all plans, with or without the switch: " + where);
        check(!certOn || now, "a certified front is the front of all plans: " + where);
        // Where the search finished, the achieved points are the front (Corollary 5.25: the
        // fixtures satisfy the triangle inequality and their flights last at least 1). This is a
        // property of these plans, which the solver does not rely on.
        if(ts.searched && ts.complete)
            check(now, "a finished search leaves the front of the flow model: " + where + ":" + show(asPoints(on.upper)) + " against" + show(f.front));
        // Every plan realises its point; the flags say which are thread configurations.
        check(on.plans.size() == on.upper.size() && on.threadPoint.size() == on.upper.size() && on.centralFlights.size() == on.upper.size(),
              "one plan and one flag per point: " + where);
        for(std::size_t i = 0; i < on.plans.size() && i < on.upper.size(); ++i)
        {
            const zeno::PlanCheck sim = zeno::checkPlan(f.in, on.plans[i], zeno::CentralLegs::Allow);
            check(sim.ok && sim.cost == on.upper[i].cost && sim.makespan == on.upper[i].makespan, "the plan of a point: " + sim.error + ": " + where);
            check((on.centralFlights[i] != 0) == zeno::fliesCentral(on.plans[i], f.in.n()), "the flag of a point: " + where);
            check(!on.centralFlights[i] || on.threadPoint[i], "only thread configurations fly between central cities: " + where);
            check(!on.threadPoint[i] || !weaklyDominated(asPoints(off.upper), {on.upper[i].cost, on.upper[i].makespan}),
                  "a thread configuration is kept only where it improves the achieved points: " + where);
        }
        withCentral += on.fliesCentral();
        // The family itself, on the whole plane, where it is small: its Pareto set is the front.
        if(f.in.n() <= 3)
        {
            zeno::ThreadConfigOptions whole = unlimited();
            whole.work = 40'000'000;
            const zeno::ThreadConfigResult all = zeno::threadConfigurations(f.in, kWhole, whole);
            if(all.complete)
            {
                ++family;
                check(asPoints(all) == f.front, "the Pareto set of the thread configurations is the front of the flow model: " + where + ":" +
                                                    show(asPoints(all)) + " against" + show(f.front));
            }
        }
        // Certificates: every front that the bounds close has one (the fixtures satisfy (T)), and
        // the checker accepts it. It lists the central flights its plans fly.
        if(!certOn)
            continue;
        check(on.exact() && !zeno::noCertificateReason(f.in, on).has_value(), "no obstacle to the certificate: " + where);
        const zeno::Certificate made = zeno::makeBracketCertificate(f.in, on);
        const std::vector<zeno::CentralEntry> flown = zeno::centralFlightsOf(f.in, on.plans);
        check(made.central.empty() == !(on.fliesCentral() || on.usesPriceCentral()), "central flights are listed exactly when flown, or when a price bound is verified on them: " + where);
        for(const zeno::CentralEntry& e : flown)
            check(std::ranges::find(made.central, e) != made.central.end(), "the flights flown are listed: " + where);
        for(const zeno::CentralEntry& e : made.central)
            check(e.i < e.j && e.duration == f.in.centralFlight(e.i, e.j), "an entry is the table's: " + where);
        const zeno::CertificateCheck verdict = verdictOf(made);
        check(verdict.ok && verdict.centralFlights == made.central.size(),
              "the certificate is accepted: " + where + (verdict.errors.empty() ? std::string() : ": " + verdict.errors[0]));
        ++certificates;
        withEntries += !made.central.empty();
        if(flown.empty() || !verdict.ok)
            continue;
        // Mutants of a certificate whose plans fly between central cities.
        const auto rejected = [&](zeno::Certificate changed, const std::string& what) {
            ++mutants;
            check(!verdictOf(changed).ok, "a mutant is rejected: " + what + ": " + where);
        };
        {
            zeno::Certificate changed = made;
            changed.central.clear();
            rejected(changed, "the central block removed");
        }
        for(const zeno::CentralEntry& e : flown)
        {
            zeno::Certificate changed = made;
            std::erase(changed.central, e);
            rejected(changed, "a flown entry removed");
            changed = made;
            for(zeno::CentralEntry& listed : changed.central)
                if(listed == e)
                    ++listed.duration;
            rejected(changed, "a flown entry lengthened");
        }
        for(std::size_t i = 0; i < on.upper.size(); ++i)
        {
            if(!on.threadPoint[i])
                continue;
            zeno::Certificate changed = made;
            --changed.front[i].cost;
            rejected(changed, "the point of a thread configuration made cheaper");
            changed = made;
            --changed.front[i].makespan;
            rejected(changed, "the point of a thread configuration made faster");
            changed = made;
            bool lengthened = false;
            for(auto& legs : changed.plans[i].planes)
                for(auto& leg : legs)
                    if(!lengthened && leg.from >= 1 && leg.from <= f.in.n() && leg.to >= 1 && leg.to <= f.in.n())
                    {
                        ++leg.arrive;
                        lengthened = true;
                    }
            if(lengthened)
                rejected(changed, "a central leg lengthened");
        }
    }
    std::cerr << "flow model: " << cases.size() << " fronts, " << applied << " of instances that qualify; with the switch off " << wasTrue
              << " are the front of all plans and " << exactOff << " are certified; with it on " << isTrue << " are that front (" << improved
              << " improved), " << exactOn << " certified; " << searched << " searched, " << complete << " to the end; " << withCentral
              << " with a plan that flies between central cities, " << certificates << " certificates accepted, " << withEntries
              << " of them with central flights, " << mutants << " mutants rejected; the family itself is the front on " << family << " small instances\n";
    check(certificates == exactOn && withEntries >= 5 && mutants >= 20, "every certified front has an accepted certificate");
    check(improved >= 8 && isTrue > wasTrue, "the fixtures include fronts that central flights improve");
    check(family >= 20, "the family is compared with the flow model");
}

// --- 5. Where the search applies ---------------------------------------------------------------

void testApplies()
{
    // Example 5.10 with one passenger more: d = (1, 3), dbar = (3, 1), c = (6, 1), a central flight of 2.
    zeno::Instance in;
    in.d = {1, 3};
    in.dbar = {3, 1};
    in.c = {6, 1};
    in.t = 4;
    in.p = 2;
    in.central = zeno::FlightTable{{0, 2}, {2, 0}};
    check(zeno::threadConfigurationsApply(in) && !zeno::runConfigurationsApply(in), "t = p + 2");
    zeno::Instance other = in;
    other.t = 3;
    check(!zeno::threadConfigurationsApply(other) && zeno::runConfigurationsApply(other), "t = p + 1 is the run configurations'");
    other = in;
    other.t = 2;
    check(!zeno::threadConfigurationsApply(other), "t = p");
    other = in;
    other.central.reset();
    check(!zeno::threadConfigurationsApply(other), "the default table satisfies (A1-NS)");
    other = in;
    other.dbar = other.d;
    check(!zeno::threadConfigurationsApply(other), "symmetric durations");
    other = in;
    other.central = zeno::FlightTable{{0, 9}, {9, 0}};
    check(zeno::checkFlights(other).a1ns && !zeno::threadConfigurationsApply(other), "a table under (A1-NS)");
    bool thrown = false;
    try
    {
        other = in;
        other.t = 2;
        (void)zeno::threadConfigurations(other, kWhole);
    }
    catch(const std::invalid_argument&)
    {
        thrown = true;
    }
    check(thrown, "threadConfigurations needs t > p");
    // No target: nothing is searched.
    const zeno::ThreadConfigResult none = zeno::threadConfigurations(in, {});
    check(none.points.empty() && none.complete && none.work == 0, "no target, no search");
    // The switch, and all=off.
    zeno::SolveOptions options;
    options.threads = 1;
    zeno::applySwitches(options.switches, "thread-configs=off");
    check(!options.switches.threadConfigs && options.switches.runConfigs, "the switch thread-configs");
    zeno::applySwitches(options.switches, "all=off");
    check(!zeno::solveBracket(in, options).thread.applied, "all=off turns the search off");
    const std::vector<std::string_view> names = zeno::switchNames();
    check(std::ranges::find(names, std::string_view("thread-configs")) != names.end(), "the switch is named");
    // Two runs of the solver give the same bracket.
    zeno::SolveOptions defaults;
    defaults.threads = 1;
    const zeno::BracketResult a = zeno::solveBracket(in, defaults), b = zeno::solveBracket(in, defaults);
    check(a.upper == b.upper && a.thread.work == b.thread.work && a.threadPoint == b.threadPoint && a.gapProof == b.gapProof, "two runs, one bracket");
}
} // namespace

int main(int argc, char** argv)
{
    if(argc != 2)
    {
        std::cerr << "usage: ut-thread-configs FIXTURES\n";
        return 2;
    }
    testEnumeration();
    testRunConfigurations();
    testBracket(argv[1]);
    testApplies();
    if(failures)
    {
        std::cerr << failures << " failure(s)\n";
        return EXIT_FAILURE;
    }
    std::cout << "ut-thread-configs: ok\n";
    return EXIT_SUCCESS;
}
