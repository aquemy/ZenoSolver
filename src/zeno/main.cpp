// zeno: exact Pareto fronts of MultiZenoTravel instances.
//
//   zeno [front] [instance options] [solver options]
//   zeno check CERTIFICATE
//   zeno graph FILE [options]
//   zeno pddl [instance options] [-O FILE] [--no-front]
//   zeno generate [instance options] [-O FILE]
//
// The instance options are those of the 2016 solvers and build the same
// instances, plus metric instances (--metric; zeno --help).
#include <zeno/certificate.hpp>
#include <zeno/flights.hpp>
#include <zeno/graph.hpp>
#include <zeno/graph_solve.hpp>
#include <zeno/io.hpp>
#include <zeno/no_handover.hpp>
#include <zeno/ns.hpp>
#include <zeno/solve.hpp>
#include <zeno/stats_json.hpp>

#include <zeno/commit.hpp> // generated at build time (cmake/commit.cmake)

#include <algorithm>
#include <fstream>
#include <iterator>
#include <iostream>
#include <map>
#include <optional>
#include <ranges>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace
{
constexpr std::string_view kUsage = R"(usage: zeno [front] [instance options] [solver options]
       zeno check CERTIFICATE
       zeno graph FILE [--plans] [--certificate FILE] [--stats]
                       [--thread-work N] [--no-threads] [--no-closure]
       zeno pddl [instance options] [-O FILE] [--no-front]
       zeno generate [instance options] [-O FILE]

front     Pareto front (cost, makespan) as "cost makespan" lines by
          increasing cost (the default command). Exact for symmetric
          instances whose central flights satisfy (A1) or the triangle
          inequality (AΔ) (Theorems 4.4 and 4.5; in Lean,
          solveFront_isParetoFront_ATri): the default table satisfies (A1),
          --metric tables (AΔ). With a central-flight table,
          stderr says which holds, or warns that the front may not be exact
          (Example 4.7). For non-symmetric instances: achieved points
          (simulated plans) and, on stderr, which gaps a lower bound
          certifies, and the work bound on the fastest makespan
          (Proposition 3.7), which needs no assumption on the central
          flights beyond the symmetry zeno requires of every table.
          With one passenger more than planes (t = p + 1, two planes or
          more) and central flights that violate (A1-NS), the achieved
          points include plans that fly between central cities (the run
          configurations of doc/theory/guarantees.md, Definition 7.5), each
          checked by simulation; they add points and no bound, and the
          certificate of a front with such a plan lists the central
          flights the plans fly.
          With two passengers or more beyond the planes (t >= p + 2) and
          central flights that violate (A1-NS), the achieved points include
          plans that fly between central cities too (the thread
          configurations of doc/theory/exact-front.md, Definition 5.23),
          searched within a work limit where the bounds leave a gap or the
          fastest point uncertified, each checked by simulation; they add
          points and no bound, and the certificate of a front with such a
          plan lists the central flights the plans fly.
          Under the hub triangles (T), a gap or a fastest point that the
          price bound (Proposition 3.8) leaves open on the least central
          table that (T) allows is tried on the instance's own central
          flights; the front is then exact for the central tables that
          agree with the central flights the bound relies on, which stderr
          names and the certificate lists (Theorem 8.13).
          Exact for a non-symmetric instance with one plane whose central
          flights satisfy the hub triangles through C_I (H), crossed
          durations included (Corollary 5.18; in Lean,
          solveFrontNH_isParetoFront_one_hub): the front of the odd
          multisets of 2t - 1 landings
check     verify a front certificate (doc/certificate-format.md) and print
          the assumptions it relied on (S; A1|AD: central flights satisfy
          (A1) or (AΔ), as for the Lean checker, Cert.check_sound_A1 and
          Cert.check_sound_ATri; A1-NS; T+AL: central flights satisfy the
          hub triangles (T), for aligned durations, which the checker tests,
          Cert2.check_sound_aligned; T: central flights satisfy the hub
          triangles (T), for the work bound on the fastest point,
          Cert2.check_sound_work; H: central flights satisfy the hub
          triangles through C_I, for one plane, which the checker tests,
          Cert2.checkOdd_sound). A certificate that lists central flights
          (a `central` block) states the front for the central tables that
          agree with them, CentralCert.check_sound_listed; its bounds of the
          kind price-central are verified on the listed flights,
          CentralCert.checkPrice_sound_listed. A gap of the kind split is
          closed by a tree of case splits on the numbers of landings in the
          cities, each case by a price bound with charges on the landings
          (Theorem 8.15), CentralCert.checkSplit_sound_listed. A certificate
          of version 3 states the front of an instance on a flight graph
          (doc/graph-format.md), with no assumption: its plans are simulated
          on the listed flights and its bounds verified on them
          (Theorem 8.17), GraphCert.check_sound
graph     the front of an instance on a flight graph (doc/graph-format.md),
          whose flights may be one-way, join the hubs or a location to
          itself: "cost makespan" lines by increasing cost, achieved by plans
          simulated on the graph (thread configurations on the graph, with
          Pareto-optimal ways, within --thread-work N timetables, default
          20000000; and, for an undirected connected graph without a flight
          between the hubs, the clique solver on its metric closure, the
          plans unfolded along shortest paths). Every bound (the fastest
          point, every gap, the cost floor) is a tree of case splits on the
          landings of the cities, each case closed by the price bound on the
          graph (Proposition 8.16), searched by a linear program. stderr
          says which are certified; the front is exact when all are and the
          certificate (version 3, --certificate FILE) is accepted by the
          checker (Theorem 8.17, GraphCert.check_sound), and a bracket
          otherwise, with its open gaps and their lower bounds
pddl      write the instance as a PDDL problem for pddl/multi-zeno-travel.pddl,
          with its front as comments unless --no-front (default file
          zeno<n>n<t>t<p>pMulti.pddl)
generate  write the instance as a data file for -d (default: standard output)

)";

constexpr std::string_view kSolverHelp = R"(
Solver (front):
  --threads N          worker threads (default: all cores)
  --levels MODE        auto (default), sweep (bracket every level) or search
                       (bisect for the breakpoints; for wide level ranges)
  --no-handover        the front of the plans without hand-over instead (no
                       passenger changes plane; Theorem 5.17): the partitions
                       of 2t - p landings into p groups of odd sizes, a landing
                       at x weighing d_x + dbar_x. Any durations; exact when
                       the central flights satisfy (H) or (A1-NS). With
                       --plans, the plans fly crossings only
  --plans              after the front, print a plan for every point (checked
                       by simulation): one line per plane, legs as
                       from->to[depart,arrive] with the passenger carried (pK)
  --certificate FILE   write a certificate of the front to FILE
  --stats              print solver statistics on stderr
  --stats-json FILE    write the statistics, the front and one record per gap
                       (the bound that closes it and the bounds computed) to
                       FILE as one JSON object (doc/stats-json.md)
  --splits FILE        non-symmetric instances under the hub triangles (T): read
                       trees of case splits on the landings of the cities
                       from FILE, one per line as '<level> <tree>' (the tree
                       as in a `split` gap, doc/certificate-format.md). A gap
                       that no bound and no price certifies is certified by
                       a tree at its level whose bound, verified here,
                       reaches the cost to prove (Theorem 8.15); a tree that
                       does not is ignored. The solver does not search for
                       trees (experiments/E22_split finds them)
  --refine-seconds S   non-symmetric instances: stop refining open gaps after
                       S seconds (default 30); they stay open, with their bounds
  --switches LIST      turn algorithmic optimisations on or off, for ablation
                       benchmarks: name=on|off,... (all=off: every one off).
                       Each is exact: the front does not change. Two switches
                       are not optimisations: run-configs=off (t = p + 1) and
                       thread-configs=off (t >= p + 2) drop the plans that fly
                       between central cities from the achieved points of a
                       bracket. And price-central=off
                       keeps the price bound on the least central table that
                       the hub triangles (T) allow: fewer fronts are certified,
                       and a certified front holds for every table under (T)
  -h, --help           this help
)";

std::string location(int loc, int n)
{
    if(loc == 0)
        return "CI";
    if(loc == n + 1)
        return "CG";
    return "c" + std::to_string(loc);
}

void printPlans(const zeno::Front& front, const std::vector<zeno::Plan>& plans, int n)
{
    for(std::size_t i = front.size(); i-- > 0;)
    {
        std::cout << "\n# cost " << front[i].cost << ", makespan " << front[i].makespan << "\n";
        const auto& plan = plans[i];
        for(std::size_t k = 0; k < plan.planes.size(); ++k)
        {
            std::cout << "plane " << k + 1 << ":";
            for(const auto& leg : plan.planes[k])
            {
                std::cout << " " << location(leg.from, n) << "->" << location(leg.to, n) << "[" << leg.depart << "," << leg.arrive << "]";
                if(leg.passenger >= 0)
                    std::cout << "p" << leg.passenger + 1;
            }
            std::cout << "\n";
        }
    }
}

void printStats(const zeno::SolveStats& s)
{
    std::cerr << "levels " << s.lowestLevel << ".." << s.highestLevel << " (x" << s.scale << ", " << s.levels << " levels)"
              << ", cities " << s.reducedCities << ", max tree " << s.maxTree << "\n"
              << "settled: bracket " << s.closedByBracket << ", pairs " << s.closedByPairs << ", chains " << s.closedByChains
              << ", monotone " << s.closedByMonotonicity << ", exact " << s.exactCalls << "\n"
              << "work: " << s.work.states << " states, " << s.work.relaxations << " relaxations\n"
              << "seconds: table " << s.secondsTable << ", bracket " << s.secondsBracket << ", chains " << s.secondsChains
              << ", exact " << s.secondsExact << ", plans " << s.secondsPlans << "\n";
}

/// Value of an option taking one argument; removes both tokens from `rest`.
std::optional<std::string> takeValue(std::vector<std::string>& rest, std::string_view flag)
{
    for(std::size_t i = 0; i < rest.size(); ++i)
        if(rest[i] == flag)
        {
            if(i + 1 >= rest.size())
                throw std::invalid_argument("missing value for " + std::string(flag));
            std::string value = rest[i + 1];
            rest.erase(rest.begin() + static_cast<std::ptrdiff_t>(i), rest.begin() + static_cast<std::ptrdiff_t>(i) + 2);
            return value;
        }
    return std::nullopt;
}

bool takeFlag(std::vector<std::string>& rest, std::string_view flag)
{
    const auto it = std::ranges::find(rest, flag);
    if(it == rest.end())
        return false;
    rest.erase(it);
    return true;
}

void rejectLeftovers(const std::vector<std::string>& rest)
{
    if(!rest.empty())
        throw std::invalid_argument("unknown option " + rest.front() + " (see zeno --help)");
}

std::ofstream openOutput(const std::string& path)
{
    std::ofstream out(path);
    if(!out)
        throw std::runtime_error("cannot write " + path);
    return out;
}

// --stats-json: the statistics, the front and one record per gap as JSON.
void writeStatsFile(const std::optional<std::string>& path, const zeno::Instance& instance, const zeno::SolveResult& result, unsigned threads)
{
    if(!path)
        return;
    auto out = openOutput(*path);
    zeno::writeStatsJson(out, instance, result, {ZS_COMMIT, ZS_COMMIT_DIRTY != 0}, threads);
    out.close();
    if(!out)
        throw std::runtime_error("cannot write " + *path);
}

void writeStatsFile(const std::optional<std::string>& path, const zeno::Instance& instance, const zeno::BracketResult& result)
{
    if(!path)
        return;
    auto out = openOutput(*path);
    zeno::writeStatsJson(out, instance, result, {ZS_COMMIT, ZS_COMMIT_DIRTY != 0});
    out.close();
    if(!out)
        throw std::runtime_error("cannot write " + *path);
}

// Symmetric instances with a central-flight table: which assumption makes the
// front exact, or a warning when neither (A1) nor (AΔ) holds.
void reportFlights(const zeno::Instance& instance, const zeno::Front& front)
{
    if(!instance.central)
        return; // the default table satisfies (A1)
    const zeno::FlightAssumptions flights = zeno::checkFlights(instance);
    if(flights.a1)
    {
        std::cerr << "central flights satisfy (A1)" << (flights.triangle ? " and (AΔ)" : "") << ": the front is exact (Theorems 4.4 and 4.5)\n";
        return;
    }
    if(flights.triangle)
    {
        std::cerr << "central flights satisfy (AΔ), not (A1): the front is exact (Theorems 4.4 and 4.5)\n";
        return;
    }
    const auto gaps = zeno::symmetricGaps(instance, front);
    const auto unproved = static_cast<std::size_t>(std::ranges::count(gaps, zeno::GapBound::Forest));
    if(unproved == 0)
    {
        std::cerr << "central flights satisfy neither (A1) nor (AΔ), but the relaxation L certifies every gap (Lemma 3.5): the front is exact\n";
        return;
    }
    std::cerr << "warning: central flights satisfy neither (A1) nor (AΔ), so the front may not be exact (Example 4.7). Every point is achieved "
              << "without central flights, and the relaxation L (Lemma 3.5) certifies " << gaps.size() - unproved << " of " << gaps.size()
              << " gaps; the others need (A1) or (AΔ):\n";
    for(std::size_t i = 0; i < gaps.size(); ++i)
        if(gaps[i] == zeno::GapBound::Forest)
            std::cerr << "  unproved gap between makespans " << front[i].makespan << " and " << front[i + 1].makespan << ": a plan with makespan < "
                      << front[i + 1].makespan << " may cost less than " << front[i].cost << "\n";
}

const char* proofName(zeno::GapProof proof)
{
    switch(proof)
    {
        case zeno::GapProof::Open: return "open";
        case zeno::GapProof::Relaxed: return "relaxed";
        case zeno::GapProof::Roles: return "roles";
        case zeno::GapProof::Lagrangian: return "lagrangian";
        case zeno::GapProof::Search: return "search";
        case zeno::GapProof::Balanced: return "balanced";
        case zeno::GapProof::Odd: return "odd";
    }
    return "?";
}

// --no-handover: the front of the plans in which no passenger changes plane
// (Theorems 5.17 and 6.11 of the theory note), for any durations.
int runNoHandover(const zeno::Instance& instance, unsigned threads, bool plans, bool stats)
{
    const zeno::NoHandoverResult result = zeno::solveNoHandover(instance, threads, plans);
    for(const auto& point : std::views::reverse(result.front))
        std::cout << point.cost << " " << point.makespan << "\n";
    if(plans)
        printPlans(result.front, result.plans, instance.n());
    if(instance.central)
    {
        const bool hub = zeno::hubTrianglesCI(instance);
        const bool a1ns = zeno::checkFlights(instance).a1ns;
        if(hub || a1ns)
            std::cerr << "central flights satisfy " << (hub ? "(H)" : "") << (hub && a1ns ? " and " : "") << (a1ns ? "(A1-NS)" : "")
                      << ": the front without hand-over is exact (Theorem 5.17)\n";
        else
            std::cerr << "warning: central flights satisfy neither (H) nor (A1-NS), so plans without hand-over that fly central flights may "
                         "beat this front; every point is achieved without central flights (Theorem 5.17(a))\n";
    }
    if(stats)
        std::cerr << "levels 0.." << result.highestLevel << ", evaluated " << result.evaluations << "\n";
    return 0;
}

// Non-symmetric instances: the certified bracket of zeno::solveBracket.
int runBracket(const zeno::Instance& instance, zeno::SolveOptions options, bool plans, const std::optional<std::string>& certificate, bool stats,
               const std::optional<std::string>& statsJson, const std::optional<std::string>& splits)
{
    options.plans = plans || certificate.has_value();
    zeno::BracketResult solved = zeno::solveBracket(instance, options);
    // --splits: trees of case splits found outside the solver, each verified here (evaluateSplit).
    std::size_t splitsRead = 0;
    if(splits)
    {
        std::ifstream file(*splits);
        if(!file)
            throw std::runtime_error("cannot open " + *splits);
        const std::vector<zeno::SplitProof> proofs = zeno::readSplitProofs(file, instance.n());
        splitsRead = proofs.size();
        zeno::applySplits(instance, solved, proofs);
    }
    const zeno::BracketResult& result = solved;
    for(const auto& point : std::views::reverse(result.upper))
        std::cout << point.cost << " " << point.makespan << "\n";
    if(plans)
    {
        zeno::SolveResult shown;
        shown.front = result.upper;
        shown.plans = result.plans;
        printPlans(shown.front, shown.plans, instance.n());
    }
    // Every bound but lemma R needs every plan to be weakly dominated by a
    // scheduled configuration. Two routes prove it: (A1-NS) (Theorem 5.3,
    // Corollary 5.4), or the hub triangles (T) for aligned durations (Theorem
    // 5.12). A central-flight table may give neither. (AΔ) alone is not
    // enough: with a crossed pair of cities, short central flights can beat
    // every role configuration (Example 5.10 of the theory note).
    const zeno::FlightAssumptions flights = zeno::checkFlights(instance);
    const zeno::Alignment& alignment = flights.alignment;
    const bool dominated = flights.schedDominated();
    const char* const route = flights.a1ns ? "A1-NS" : zeno::kAlignedRoute; // read when `dominated`
    const char* const needs = "(A1-NS), or (T) and aligned durations";
    // With one plane and central flights that satisfy the hub triangles
    // through C_I (H), the result is the exact front of Corollary 5.18
    // (zeno::solveOnePlane): every bound is GapProof::Odd, which needs (H) alone.
    const bool onePlane = result.onePlane();
    const auto proved = [&](zeno::GapProof proof) {
        return proof == zeno::GapProof::Relaxed || proof == zeno::GapProof::Odd || (dominated && proof != zeno::GapProof::Open);
    };
    const auto city = [](int i) { return "c" + std::to_string(i + 1); };
    if(alignment.aligned)
        std::cerr << "hub durations are aligned: C_I and C_G rank no two cities in opposite orders\n";
    else
    {
        const auto x = static_cast<std::size_t>(alignment.x), y = static_cast<std::size_t>(alignment.y);
        std::cerr << "hub durations are not aligned: " << alignment.crossedPairs << (alignment.crossedPairs == 1 ? " crossed pair" : " crossed pairs")
                  << " of cities, for example " << city(alignment.x) << " and " << city(alignment.y) << " (d " << instance.d[x] << " < "
                  << instance.d[y] << ", dbar " << instance.dbar[x] << " > " << instance.dbar[y] << ")\n";
    }
    if(onePlane)
        std::cerr << "one plane, and the central flights satisfy the hub triangles through C_I (H): the front of all plans is the front of the "
                     "odd multisets of 2t - 1 landings, a landing at x weighing d_x + dbar_x, whatever the durations to C_G (Corollary 5.18)\n";
    else if(instance.central)
    {
        if(flights.a1ns)
            std::cerr << "central flights satisfy (A1-NS)\n";
        else if(flights.alignedRoute())
            std::cerr << "central flights violate (A1-NS) but satisfy the hub triangles (T), and the durations are aligned: the bounds below "
                         "hold by Theorem 5.12\n";
        else
        {
            std::cerr << "warning: central flights violate (A1-NS), which every bound but lemma R needs (Corollary 5.4), so only lemma R"
                      << (flights.hubTriangles && options.switches.priceBound ? ", the work bound (Proposition 3.7) and the price bound (Proposition 3.8)"
                                                                               : " and the work bound (Proposition 3.7)")
                      << " count below (under (AΔ) alone, short central flights can beat role "
                         "configurations: Example 5.10). Theorem 5.12 does not apply either: ";
            if(!flights.hubTriangles)
                std::cerr << "the central flight between " << city(flights.shortI) << " and " << city(flights.shortJ) << " ("
                          << instance.centralFlight(flights.shortI, flights.shortJ) << ") violates the hub triangles (T)";
            if(!flights.hubTriangles && !alignment.aligned)
                std::cerr << ", and ";
            if(!alignment.aligned)
                std::cerr << "the durations are not aligned";
            std::cerr << "\n";
        }
    }
    // A gap is certified by a bound that holds for these flights, or by prices
    // (Proposition 3.8, searched under (T) for the others).
    const auto byPrice = [&](std::size_t i) { return i < result.gapPrice.size() && result.gapPrice[i].has_value(); };
    // Or by a tree of case splits given with --splits (Theorem 8.15).
    const auto bySplit = [&](std::size_t i) { return result.bySplit(i); };
    std::size_t closed = 0;
    for(std::size_t i = 0; i < result.gapProof.size(); ++i)
        closed += proved(result.gapProof[i]) || byPrice(i) || bySplit(i);
    // The fastest point is certified by the bound the bracket found, when that
    // bound reaches it and holds for these flights, or by the work bound W of
    // Proposition 3.7, which holds for the central flights of the instance
    // whatever they are: the solver knows the table, so W uses the shortest
    // route from C_I to C_G in it. The lower bound on the fastest makespan is
    // the larger of the two that hold: the bracket's (lemma R's unless the
    // flights give schedulable domination) and W.
    const zeno::Time fastestMakespan = result.upper.front().makespan;
    const zeno::WorkBound& work = result.work;
    if(work.bound > fastestMakespan)
        throw std::logic_error("the work bound exceeds the makespan of an achieved plan");
    const bool fastestReached = result.fastestLower == fastestMakespan;
    const bool fastestByBounds = fastestReached && proved(result.fastestProof);
    const bool fastestByWork = result.fastestByWork();
    const bool fastestByPrice = result.fastestPrice.has_value();
    const bool fastest = fastestByBounds || fastestByWork || fastestByPrice;
    const zeno::Time bracketBound = proved(result.fastestProof) ? result.fastestLower : result.fastestRelaxed;
    const zeno::Time fastestBound = std::max(bracketBound, work.bound);
    // A front is called exact only when a certificate can state it. One case
    // is left where the bounds close and none can: the work bound of a table
    // that violates (T) (zeno::noCertificateReason).
    const bool closedByBounds = fastest && closed == result.gapProof.size();
    const std::optional<std::string> obstacle = closedByBounds ? zeno::noCertificateReason(instance, result) : std::nullopt;
    const bool exact = closedByBounds && !obstacle;
    std::cerr << "non-symmetric instance: " << result.upper.size() << " achieved points; fastest makespan "
              << (fastest ? std::string("certified")
                          : "not certified (no plan is faster than " + std::to_string(fastestBound) +
                                (fastestReached ? std::string(", and the bound that reaches ") + std::to_string(fastestMakespan) + " needs " + needs : "") + ")")
              << "; " << closed << " of " << result.gapProof.size() << " gaps certified; "
              << (exact ? "the front is exact"
                        : obstacle ? "the bounds close the front for these central flights, but no certificate can state it, so it is not reported as exact"
                                   : "the front is a bracket");
    // The assumption of the bounds that certify: the closed gaps other than
    // lemma R's, and the fastest point's bound unless W certifies it, which
    // needs none. BracketResult names it after its first route. The price
    // bound needs (T), "T" unless the route is "T+AL", which states it.
    const auto needsRoute = [](zeno::GapProof proof) {
        return proof != zeno::GapProof::Open && proof != zeno::GapProof::Relaxed && proof != zeno::GapProof::Odd;
    };
    bool usesRoute = !fastestByWork && !fastestByPrice && needsRoute(result.fastestProof);
    bool usesPrice = fastestByPrice;
    for(std::size_t i = 0; i < result.gapProof.size(); ++i)
    {
        usesRoute = usesRoute || (!byPrice(i) && !bySplit(i) && needsRoute(result.gapProof[i]));
        usesPrice = usesPrice || byPrice(i) || bySplit(i);
    }
    const bool routeStatesT = usesRoute && std::string_view(route) == zeno::kAlignedRoute;
    if(exact && onePlane)
        std::cerr << ", assuming " << zeno::kHubTrianglesCI;
    else if(exact && (usesRoute || usesPrice))
    {
        std::cerr << ", assuming " << (usesRoute ? route : "");
        if(usesPrice && !routeStatesT)
            std::cerr << (usesRoute ? " and " : "") << zeno::kHubTriangles;
    }
    std::cerr << "\n";
    std::cerr << "  work bound (Proposition 3.7): no plan is faster than W = ceil((2t - p) Phi / p) = " << work.bound << ", where Phi = " << work.phi
              << " is the shortest route from C_I to C_G in the central flight table";
    if(work.phi < work.hubPhi)
        std::cerr << " (through central flights; min_i (d_i + dbar_i) = " << work.hubPhi << ")";
    else
        std::cerr << ", min_i (d_i + dbar_i)";
    std::cerr << "; it needs no assumption on the central flights beyond the symmetry zeno requires of every table; "
              << (!fastestByWork    ? "the fastest plan found takes " + std::to_string(fastestMakespan)
                  : fastestByBounds ? "the fastest plan found takes " + std::to_string(fastestMakespan) + ", so W certifies it too"
                                    : "the fastest plan found takes " + std::to_string(fastestMakespan) + ", so W certifies it")
              << "\n";
    if(obstacle)
        std::cerr << "  " << *obstacle << "\n";
    // The run configurations (t = p + 1): achieved points only.
    const auto count = [](const std::vector<char>& flags) { return std::ranges::count_if(flags, [](char c) { return c != 0; }); };
    if(result.run.applied)
    {
        const auto runs = count(result.runPoint), central = count(result.centralFlights);
        std::cerr << "  run configurations (t = p + 1; doc/theory/guarantees.md, Definition 7.5): ";
        if(runs == 0)
            std::cerr << "none improves the achieved points";
        else
            std::cerr << runs << " of the " << result.upper.size() << " achieved points " << (runs == 1 ? "is the plan of a run configuration, " : "are plans of run configurations, ")
                      << central << " with flights between central cities; each is checked by simulation and "
                      << "certifies nothing";
        if(!result.run.complete)
            std::cerr << " (the enumeration stopped at its work limit, after every return route through at most " << result.run.routeCities
                      << (result.run.routeCities == 1 ? " city)" : " cities)");
        std::cerr << "\n";
    }
    // The thread configurations (t >= p + 2): achieved points only.
    if(result.thread.applied)
    {
        const auto& ts = result.thread;
        const auto threads = count(result.threadPoint);
        std::int64_t central = 0;
        for(std::size_t i = 0; i < result.threadPoint.size(); ++i)
            central += result.threadPoint[i] && result.centralFlights[i];
        std::cerr << "  thread configurations (t >= p + 2; doc/theory/exact-front.md, Definition 5.23): ";
        if(!ts.searched)
            std::cerr << "not searched, the fastest point and every gap are certified";
        else if(threads == 0)
            std::cerr << "none improves the achieved points";
        else
            std::cerr << threads << " of the " << result.upper.size() << " achieved points "
                      << (threads == 1 ? "is the plan of a thread configuration, " : "are plans of thread configurations, ") << central
                      << " with flights between central cities; each is checked by simulation and certifies nothing";
        if(ts.searched && ts.workCut)
            std::cerr << " (the search stopped at its work limit, after every set of return routes through at most " << ts.routeCities
                      << (ts.routeCities == 1 ? " city in total" : " cities in total") << (ts.setsCut > 0 ? " but those it left unfinished)" : ")");
        else if(ts.searched && ts.setsCut > 0)
            std::cerr << " (the search left " << ts.setsCut << (ts.setsCut == 1 ? " set" : " sets") << " of return routes unfinished at the work limit of a set)";
        std::cerr << "\n";
    }
    // A price bound verified on the listed central flights (switch price-central).
    const auto onListed = [&](std::size_t i) { return i < result.gapPriceCentral.size() && result.gapPriceCentral[i] != 0; };
    const auto describe = [&](const zeno::PriceProof& proof, bool listed) {
        return "prices on " + std::to_string(proof.prices.size()) + (proof.prices.size() == 1 ? " flight" : " flights") + ", denominator " +
               std::to_string(proof.q) +
               (listed ? ", verified on the listed central flights" : ", verified on the least central table that the hub triangles (T) allow");
    };
    if(result.usesPriceCentral())
    {
        std::size_t bounds = result.fastestPriceCentral ? 1 : 0;
        for(std::size_t i = 0; i < result.gapProof.size(); ++i)
            bounds += onListed(i);
        std::cerr << "  price bound on the instance's central flights (Theorem 8.13): " << bounds << (bounds == 1 ? " bound is" : " bounds are")
                  << " verified on " << result.priceCentral.size() << " listed central " << (result.priceCentral.size() == 1 ? "flight" : "flights") << " (";
        for(std::size_t k = 0; k < result.priceCentral.size(); ++k)
            std::cerr << (k ? ", " : "") << city(result.priceCentral[k].i) << "-" << city(result.priceCentral[k].j) << " "
                      << result.priceCentral[k].duration;
        std::cerr << ") and on the least durations that (T) allows for the others; " << (exact ? "the front is exact" : "these bounds hold")
                  << " for the central tables that agree with the listed flights and satisfy (T), and a certificate lists them\n";
    }
    if(splits)
    {
        std::size_t used = 0;
        for(std::size_t i = 0; i < result.gapProof.size(); ++i)
            used += bySplit(i);
        std::cerr << "  case splits (--splits): " << splitsRead << (splitsRead == 1 ? " tree" : " trees") << " read, " << used
                  << (used == 1 ? " gap" : " gaps") << " certified by one (verified on the least central table that the hub triangles (T) allow)\n";
    }
    if(fastestByPrice)
        std::cerr << "  price bound (Proposition 3.8): no plan has makespan at most " << fastestMakespan - 1 << ", so the fastest plan found ("
                  << fastestMakespan << ") is the fastest; " << describe(*result.fastestPrice, result.fastestPriceCentral) << "\n";
    for(std::size_t i = 0; i < result.gapProof.size(); ++i)
        if(!proved(result.gapProof[i]) && byPrice(i))
        {
            const zeno::PriceEvaluation e =
                zeno::evaluatePrice(instance, *result.gapPrice[i], true, onListed(i) ? result.priceCentral : std::vector<zeno::CentralEntry>{});
            std::cerr << "  gap between makespans " << result.upper[i].makespan << " and " << result.upper[i + 1].makespan
                      << " certified by the price bound (Proposition 3.8): a plan with makespan < " << result.upper[i + 1].makespan << " costs at least "
                      << (zeno::isInf(e.bound) ? std::string("infinity") : std::to_string(e.bound)) << " (achieved: " << result.upper[i].cost << "; "
                      << describe(*result.gapPrice[i], onListed(i)) << ")\n";
        }
        else if(!proved(result.gapProof[i]) && bySplit(i))
        {
            const zeno::SplitEvaluation e = zeno::evaluateSplit(instance, *result.gapSplit[i]);
            std::cerr << "  gap between makespans " << result.upper[i].makespan << " and " << result.upper[i + 1].makespan
                      << " certified by case splits on the landings of the cities (Theorem 8.15): a plan with makespan < "
                      << result.upper[i + 1].makespan << " costs at least " << (zeno::isInf(e.bound) ? std::string("infinity") : std::to_string(e.bound))
                      << " (achieved: " << result.upper[i].cost << "; " << e.leaves << (e.leaves == 1 ? " case" : " cases")
                      << ", each closed by a price bound with charges on the landings (Proposition 8.14), verified on the least central table that "
                      << "the hub triangles (T) allow; the tree was read from --splits)\n";
        }
        else if(result.gapProof[i] != zeno::GapProof::Open && !proved(result.gapProof[i]))
            std::cerr << "  unproved gap between makespans " << result.upper[i].makespan << " and " << result.upper[i + 1].makespan
                      << ": closed by the " << proofName(result.gapProof[i]) << " bound, which needs " << needs << "\n";
        else if(result.gapProof[i] == zeno::GapProof::Open)
            std::cerr << "  open gap between makespans " << result.upper[i].makespan << " and " << result.upper[i + 1].makespan
                      << ": a plan with makespan < " << result.upper[i + 1].makespan << " costs at least " << result.gapLower[i]
                      << (dominated ? "" : " if (A1-NS) held, or (T) with aligned durations") << " (achieved: " << result.upper[i].cost << "; "
                      << (result.openReason[i] == zeno::BracketResult::OpenReason::Unscheduled
                              ? "a cheaper balanced configuration exists, no schedule found within the gap"
                              : "the exact balanced program gave up")
                      << ")\n";
    writeStatsFile(statsJson, instance, result);
    if(certificate)
    {
        // A gap that the bracket left open and prices certify is not open (BracketResult::exact).
        for(std::size_t i = 0; i < result.gapProof.size(); ++i)
            if(result.gapProof[i] == zeno::GapProof::Open && !byPrice(i) && !bySplit(i))
                throw std::runtime_error("no certificate: the front is a bracket with open gaps");
        if(!result.exact())
            throw std::runtime_error("no certificate: the front is a bracket, its fastest makespan is not certified");
        auto out = openOutput(*certificate);
        zeno::writeCertificate(out, zeno::makeBracketCertificate(instance, result));
    }
    if(stats)
    {
        printStats(result.stats);
        // How the gaps were closed, for the ablation benchmarks.
        std::map<std::string, std::size_t> byProof;
        for(auto proof : result.gapProof)
            ++byProof[proof == zeno::GapProof::Open ? "open" : proofName(proof)];
        std::cerr << "gap proofs:";
        for(const auto& [name, count] : byProof)
            std::cerr << " " << name << " " << count;
        std::cerr << "\n";
        const auto yesNo = [](bool b) { return b ? "yes" : "no"; };
        std::cerr << "flights: A1-NS " << yesNo(flights.a1ns) << ", T " << yesNo(flights.hubTriangles) << ", aligned " << yesNo(alignment.aligned)
                  << ", crossed pairs " << alignment.crossedPairs << ", route " << (dominated ? route : "none") << "\n";
        // The bounds on the fastest makespan and the makespan achieved. Phi and
        // W: the work bound with the shortest route of the table; one-city:
        // with min_i (d_i + dbar_i), the bound a certificate can state (kind
        // `work`, under (T)); lemma R: the bracket's bound under no assumption;
        // bracket: the bracket's bound that holds for these flights (lemma
        // R's unless they give schedulable domination); lower: the larger of
        // bracket and W. `needed`: W certifies the fastest point and the
        // bracket does not.
        std::cerr << "work bound: Phi " << work.phi << ", W " << work.bound << ", one-city Phi " << work.hubPhi << ", one-city W " << work.hubBound
                  << ", lemma R " << result.fastestRelaxed << ", bracket " << bracketBound << ", lower " << fastestBound << ", fastest achieved "
                  << fastestMakespan << ", certifies " << yesNo(fastestByWork) << ", needed " << yesNo(fastestByWork && !fastestByBounds) << "\n";
        // The price bound (Proposition 3.8): searched under (T) for the gaps
        // and the fastest point that no other bound holding for these flights
        // certifies, within the size caps of zeno::PriceSearchOptions.
        const auto& rs = result.run;
        std::cerr << "run configurations: applied " << yesNo(rs.applied) << ", timetables " << rs.timetables << ", complete " << yesNo(rs.complete)
                  << ", routes through at most " << rs.routeCities << " cities, points " << count(result.runPoint) << ", with central flights "
                  << count(result.centralFlights) << ", rejected " << rs.rejected << "\n";
        const auto& ts = result.thread;
        std::cerr << "thread configurations: applied " << yesNo(ts.applied) << ", searched " << yesNo(ts.searched) << ", fastest point searched "
                  << yesNo(ts.fastestTarget) << ", gaps searched " << ts.gapTargets << ", sets of routes " << ts.routeSets << ", timetables "
                  << ts.timetables << ", work " << ts.work << ", complete " << yesNo(ts.complete) << ", sets of routes through at most "
                  << ts.routeCities << " cities, sets left unfinished " << ts.setsCut << ", stopped at the work limit " << yesNo(ts.workCut)
                  << ", points " << count(result.threadPoint) << ", rejected " << ts.rejected << ", seconds " << ts.seconds << "\n";
        const auto& fs = result.refinement;
        std::cerr << "refinement: rounds " << fs.rounds << ", Lagrangian bounds " << fs.lagrangianRuns << " (iterations "
                  << fs.lagrangianIterations << ", seconds " << fs.lagrangianSeconds << "), balanced programs " << fs.balancedRuns
                  << " (gave up " << fs.balancedIncomplete << ", at the time limit " << fs.balancedTimedOut << ", seconds " << fs.balancedSeconds
                  << "), schedules " << fs.schedules << " (seconds " << fs.scheduleSeconds << "), gap searches " << fs.searches << " (seconds "
                  << fs.searchSeconds << "), seconds " << fs.seconds << "\n";
        const auto& ps = result.price;
        std::cerr << "price bound: searched " << yesNo(ps.searched) << ", gaps tried " << ps.gapsTried << ", certified " << ps.gapsCertified
                  << ", beyond the size caps " << ps.gapsSkipped << ", fastest tried " << yesNo(ps.fastestTried) << ", certified "
                  << yesNo(ps.fastestCertified) << ", beyond the size caps " << yesNo(ps.fastestSkipped) << ", out of time " << ps.outOfTime
                  << ", iterations " << ps.iterations
                  << ", evaluations " << ps.evaluations << ", seconds " << ps.seconds << "\n";
        // The linear program of the prices (switch price-program), which each search solves first.
        std::cerr << "price program: searches " << ps.programSearches << ", certified " << ps.programCertified << ", finished without prices "
                  << ps.programWithoutPrices << ", no verdict " << ps.programUnfinished << ", pivots " << ps.pivots << "\n";
        // The same programs on the instance's central table (switch price-central), for what was left.
        std::cerr << "price central: searched " << yesNo(ps.centralSearched) << ", gaps tried " << ps.centralGapsTried << ", certified "
                  << ps.centralGapsCertified << ", fastest tried " << yesNo(ps.centralFastestTried) << ", certified "
                  << yesNo(ps.centralFastestCertified) << ", pivots " << ps.centralPivots << ", evaluations " << ps.centralEvaluations
                  << ", evaluations to choose the flights " << ps.centralListEvaluations << ", pairs of cities " << ps.centralPairs
                  << ", listed for the bounds " << ps.centralListed << ", seconds " << ps.centralSeconds << "\n";
    }
    return 0;
}

int runFront(const std::vector<std::string>& args)
{
    auto parsed = zeno::cli::parseInstanceArguments(args);
    auto& rest = parsed.rest;
    zeno::SolveOptions options;
    if(auto v = takeValue(rest, "--threads"))
        options.threads = static_cast<unsigned>(zeno::cli::integerValue("--threads", *v));
    if(auto v = takeValue(rest, "--levels"))
    {
        if(*v == "sweep")
            options.levels = zeno::LevelStrategy::Sweep;
        else if(*v == "search")
            options.levels = zeno::LevelStrategy::Search;
        else if(*v != "auto")
            throw std::invalid_argument("--levels takes auto, sweep or search");
    }
    if(auto v = takeValue(rest, "--refine-seconds"))
    {
        options.refineSeconds = std::stod(*v);
        if(!(options.refineSeconds >= 0))
            throw std::invalid_argument("--refine-seconds takes a non-negative number of seconds");
    }
    if(auto v = takeValue(rest, "--switches"))
        zeno::applySwitches(options.switches, *v);
    const auto certificate = takeValue(rest, "--certificate");
    const bool plans = takeFlag(rest, "--plans");
    const bool stats = takeFlag(rest, "--stats");
    const auto statsJson = takeValue(rest, "--stats-json");
    const auto splits = takeValue(rest, "--splits");
    if(statsJson && *statsJson == "-")
        throw std::invalid_argument("--stats-json needs a file: standard output carries the front");
    const bool noHandover = takeFlag(rest, "--no-handover");
    rejectLeftovers(rest);
    options.plans = plans || certificate.has_value();

    const zeno::Instance instance = zeno::cli::buildInstance(parsed);
    if(noHandover)
    {
        if(certificate || statsJson)
            throw std::invalid_argument("--no-handover writes no certificate and no statistics file");
        return runNoHandover(instance, options.threads, plans, stats);
    }
    if(!instance.symmetric())
        return runBracket(instance, options, plans, certificate, stats, statsJson, splits);
    if(splits)
        throw std::invalid_argument("--splits is for non-symmetric instances");
    const zeno::SolveResult result = zeno::solveFront(instance, options);
    for(const auto& point : std::views::reverse(result.front))
        std::cout << point.cost << " " << point.makespan << "\n";
    if(plans)
        printPlans(result.front, result.plans, instance.n());
    reportFlights(instance, result.front);
    writeStatsFile(statsJson, instance, result, options.threads);
    if(certificate)
    {
        auto out = openOutput(*certificate);
        zeno::writeCertificate(out, zeno::makeCertificate(instance, result));
    }
    if(stats)
        printStats(result.stats);
    return 0;
}

// zeno check on a certificate of format v3, a front on a flight graph (Theorem 8.17).
int runCheckGraph(const std::string& text)
{
    std::istringstream in(text);
    const zeno::GraphCertificate cert = zeno::readGraphCertificate(in);
    const zeno::GraphCertificateCheck report = zeno::checkGraphCertificate(cert);
    for(const auto& error : report.errors)
        std::cout << "error: " << error << "\n";
    if(!report.ok)
    {
        std::cout << "certificate rejected\n";
        return 2;
    }
    const auto& g = cert.instance;
    std::cout << "certificate accepted, assuming nothing\n"
              << "graph: the " << cert.front.size() << (cert.front.size() == 1 ? " point is" : " points are")
              << " the Pareto front of all feasible plans on the flight graph of " << g.n << (g.n == 1 ? " city and " : " cities and ")
              << g.flights.size() << (g.flights.size() == 1 ? " flight" : " flights")
              << "; every plan flies listed flights with their durations (checked), and " << report.cases
              << (report.cases == 1 ? " case of a tree of case splits is" : " cases of trees of case splits are")
              << " closed by price bounds with charges on the landings or on the flights, verified on the graph (checked): none faster than the first point, "
              << "none faster than a point and cheaper than the one before it, none cheaper than the last point (Proposition 8.16); "
              << "the Lean checker is proved sound with no assumption on the graph (GraphCert.check_sound, Theorem 8.17)\n";
    return 0;
}

int runCheck(const std::vector<std::string>& args)
{
    if(args.size() != 1)
        throw std::invalid_argument("usage: zeno check CERTIFICATE");
    std::ifstream file(args.front());
    if(!file)
        throw std::runtime_error("cannot open " + args.front());
    const std::string text{std::istreambuf_iterator<char>(file), std::istreambuf_iterator<char>()};
    if(zeno::certificateVersion(text) == "3")
        return runCheckGraph(text);
    std::istringstream in(text);
    const zeno::CertificateCheck report = zeno::checkCertificate(zeno::readCertificate(in));
    for(const auto& error : report.errors)
        std::cout << "error: " << error << "\n";
    if(!report.ok)
    {
        std::cout << "certificate rejected\n";
        return 2;
    }
    std::cout << "certificate accepted, assuming";
    for(const auto& a : report.relied)
        std::cout << " " << a;
    std::cout << "\n";
    if(report.split > 0)
        std::cout << "split: " << report.split << (report.split == 1 ? " gap is" : " gaps are") << " closed by case splits on the numbers of landings in "
                  << "the cities, " << report.splitCases << (report.splitCases == 1 ? " case" : " cases") << " in all; the two cases of a split cover "
                  << "every plan, and each case is closed by a price bound with charges on the landings (Proposition 8.14), verified on "
                  << (report.centralFlights > 0 ? "the listed central flights and on the least durations that the hub triangles (T) allow for the others"
                                                : "the least central table that the hub triangles (T) allow")
                  << " (checked); the Lean checker is proved sound for the central tables that satisfy (T)"
                  << (report.centralFlights > 0 ? " and agree with the listed flights" : "") << " (CentralCert.checkSplit_sound_listed)\n";
    if(report.centralFlights > 0 && report.priceCentral > 0)
        std::cout << "central: the certificate lists " << report.centralFlights << (report.centralFlights == 1 ? " central flight" : " central flights")
                  << "; a plan flies between central cities only along a listed flight, with the listed duration (checked), "
                  << report.priceCentral << (report.priceCentral == 1 ? " price bound (Proposition 3.8) is" : " price bounds (Proposition 3.8) are")
                  << " verified on the listed flights and on the least durations that the hub triangles (T) allow for the others (checked), and "
                  << "no entry contradicts a listed assumption (checked); the points are the front for the central tables that agree with the "
                  << "listed flights and satisfy the assumptions; the Lean checker is proved sound for such tables "
                  << "(CentralCert.checkPrice_sound_listed)\n";
    else if(report.centralFlights > 0)
        std::cout << "central: the plans fly " << report.centralFlights << (report.centralFlights == 1 ? " listed central flight" : " listed central flights")
                  << " with the listed durations (checked), and no entry contradicts a listed assumption (checked); the points are the front for "
                  << "the central tables that agree with the listed flights and satisfy the assumptions; the Lean checker is proved sound for such "
                  << "tables (CentralCert.check_sound_listed)\n";
    if(std::ranges::find(report.relied, std::string(zeno::kA1OrTriangle)) != report.relied.end())
        std::cout << zeno::kA1OrTriangle << ": the forest gaps hold when the central flights satisfy (A1) or (AΔ) "
                  << "(Theorem 4.4, under the hub triangles both imply); the Lean checker is proved sound under both (Cert.check_sound_A1, Cert.check_sound_ATri)\n";
    if(std::ranges::find(report.relied, std::string(zeno::kAlignedRoute)) != report.relied.end())
        std::cout << zeno::kAlignedRoute << ": the durations are aligned (checked); the bounds on role configurations hold when the central flights "
                  << "satisfy the hub triangles (T) (Theorem 5.12); the Lean checker is proved sound for such tables (Cert2.check_sound_aligned)\n";
    const bool reliedT = std::ranges::find(report.relied, std::string(zeno::kHubTriangles)) != report.relied.end();
    if(reliedT && report.reliedWork)
        std::cout << zeno::kHubTriangles << ": the fastest makespan is the work bound ceil((2t - p) min(d + dbar) / p) (checked), which no plan beats "
                  << "when the central flights satisfy the hub triangles (T) (Proposition 3.7); the Lean checker is proved sound for such tables "
                  << "(" << (report.split > 0 ? "CentralCert.checkSplit_sound_listed" : "Cert2.check_sound_work") << ")\n";
    if(report.reliedOdd)
        std::cout << zeno::kHubTrianglesCI << ": one plane (checked); the bounds on the odd multisets of 2t - 1 landings hold when the central flights "
                  << "satisfy the hub triangles through C_I (H), whatever the durations to C_G (Corollary 5.18); the Lean checker is proved sound for "
                  << "such tables (Cert2.checkOdd_sound)\n";
    if(report.reliedPrice)
        std::cout << (reliedT ? zeno::kHubTriangles : zeno::kAlignedRoute)
                  << ": the price bounds (Proposition 3.8) are verified on the least central table that the hub triangles (T) allow (checked), "
                  << "so they hold when the central flights satisfy (T); the Lean checker is proved sound for such tables ("
                  << (report.split > 0 ? "CentralCert.checkSplit_sound_listed" : "Cert2.check_sound_price") << ")\n";
    return 0;
}

// zeno graph FILE: the front of an instance on a flight graph (zeno/graph_solve.hpp).
int runGraph(const std::vector<std::string>& args)
{
    std::vector<std::string> rest = args;
    const auto certificate = takeValue(rest, "--certificate");
    const auto threadWork = takeValue(rest, "--thread-work");
    const bool plans = takeFlag(rest, "--plans");
    const bool stats = takeFlag(rest, "--stats");
    zeno::GraphSolveOptions options;
    options.threads = !takeFlag(rest, "--no-threads");
    options.closure = !takeFlag(rest, "--no-closure");
    if(threadWork)
        options.threadWork = static_cast<std::uint64_t>(zeno::cli::integerValue("--thread-work", *threadWork));
    if(rest.size() != 1)
        throw std::invalid_argument(rest.empty() ? "usage: zeno graph FILE [options] (see zeno --help)" : "unknown option " + rest[1] + " (see zeno --help)");
    std::ifstream file(rest.front());
    if(!file)
        throw std::runtime_error("cannot open " + rest.front());
    const zeno::GraphInstance g = zeno::readGraphInstance(file);
    const zeno::GraphSolveResult result = zeno::solveGraph(g, options);
    for(const auto& point : std::views::reverse(result.front))
        std::cout << point.cost << " " << point.makespan << "\n";
    if(plans)
        printPlans(result.front, result.plans, g.n);
    const auto count = [](std::size_t k, const char* one, const char* many) { return std::to_string(k) + " " + (k == 1 ? one : many); };
    std::cerr << "flight graph: " << count(static_cast<std::size_t>(g.n), "city", "cities") << ", " << count(g.flights.size(), "flight", "flights")
              << ", " << count(static_cast<std::size_t>(g.t), "passenger", "passengers") << ", " << count(static_cast<std::size_t>(g.p), "plane", "planes")
              << "\n";
    if(result.front.empty())
    {
        std::cerr << "no plan found: no route from C_I to C_G" << (g.t > g.p ? ", or none back from C_G to C_I," : "")
                  << " among the configurations searched" << (result.threadComplete ? "" : " within the work limit") << "\n";
        if(certificate)
            throw std::runtime_error("no certificate: no plan was found");
        return 0;
    }
    const auto closure = static_cast<std::size_t>(std::ranges::count(result.fromClosure, 1));
    std::cerr << "plans: " << count(result.front.size() - closure, "point", "points") << " from the thread configurations on the graph ("
              << (result.threadSearched ? (result.threadComplete ? "searched to the end" : "stopped at the work limit") : "not searched") << ", "
              << result.configurations << " timetables), " << count(closure, "point", "points") << " from the metric closure"
              << (result.closureUsed ? "" : " (not used: " + (result.closureWhy.empty() ? std::string("switched off") : result.closureWhy) + ")")
              << "; every plan is simulated on the graph\n";
    const auto leaves = [](const auto& self, const zeno::SplitTree& t) -> std::size_t {
        if(t.leaf)
            return 1;
        std::size_t k = 0;
        for(const auto& c : t.children)
            k += self(self, c);
        return k;
    };
    const auto cases = [&](const zeno::GraphBound& b) { return b.tree ? count(leaves(leaves, *b.tree), "case", "cases") : std::string(); };
    const auto bound = [](zeno::Cost b) { return zeno::isInf(b) ? std::string("infinite") : std::to_string(b); };
    if(result.fastest.tree)
        std::cerr << "fastest point: certified (" << cases(result.fastest) << ")\n";
    else
        std::cerr << "fastest point: not certified: a plan of makespan < " << result.front.front().makespan << " is not ruled out ("
                  << result.fastest.why << ")\n";
    std::size_t closed = 0;
    for(std::size_t i = 0; i < result.gaps.size(); ++i)
    {
        const zeno::GraphBound& b = result.gaps[i];
        if(b.tree)
        {
            ++closed;
            continue;
        }
        std::cerr << "  open gap between makespans " << result.front[i].makespan << " and " << result.front[i + 1].makespan << ": a plan of makespan < "
                  << result.front[i + 1].makespan << " costs at least " << bound(b.verified) << " (achieved: " << result.front[i].cost << "; " << b.why
                  << ")\n";
    }
    if(result.floor.tree)
        std::cerr << "floor: certified, no plan costs less than " << result.front.back().cost << " (" << cases(result.floor) << ")\n";
    else
        std::cerr << "floor: not certified: a plan may cost less than " << result.front.back().cost << "; every plan costs at least "
                  << bound(result.floor.verified) << " (" << result.floor.why << ")\n";
    std::cerr << closed << " of " << result.gaps.size() << " gaps certified; "
              << (result.exact ? "the front is exact: its certificate is accepted by the checker (Theorem 8.17, GraphCert.check_sound), with no "
                                 "assumption on the graph"
                               : "the front is a bracket: its points are achieved, and the bounds above are what is proved")
              << "\n";
    if(stats)
        std::cerr << "work: " << result.threadWork << " units of the thread search, " << result.configurations << " timetables, " << result.rejected
                  << " plans rejected by the simulation; seconds " << result.seconds << "\n";
    if(certificate)
    {
        if(!result.exact)
            throw std::runtime_error("no certificate: the front is a bracket");
        auto out = openOutput(*certificate);
        zeno::writeGraphCertificate(out, *result.certificate);
    }
    return 0;
}

int runPddl(const std::vector<std::string>& args)
{
    auto parsed = zeno::cli::parseInstanceArguments(args);
    const auto file = takeValue(parsed.rest, "-O");
    const bool noFront = takeFlag(parsed.rest, "--no-front");
    rejectLeftovers(parsed.rest);
    const zeno::Instance instance = zeno::cli::buildInstance(parsed);
    auto out = openOutput(file.value_or(zeno::defaultPddlName(instance)));
    if(!noFront && instance.symmetric())
    {
        const zeno::Front front = zeno::solveFront(instance).front;
        // Without (A1) or (AΔ), the front is exact only if L certifies every gap.
        if(zeno::checkFlights(instance).exactSymmetric() || std::ranges::count(zeno::symmetricGaps(instance, front), zeno::GapBound::Forest) == 0)
        {
            zeno::writePddlProblem(out, instance, &front);
            return 0;
        }
        std::cerr << "zeno: warning: central flights satisfy neither (A1) nor (AΔ), so the front may not be exact (Example 4.7); "
                     "it is not written\n";
    }
    zeno::writePddlProblem(out, instance);
    return 0;
}

int runGenerate(const std::vector<std::string>& args)
{
    auto parsed = zeno::cli::parseInstanceArguments(args);
    const auto file = takeValue(parsed.rest, "-O");
    rejectLeftovers(parsed.rest);
    const zeno::Instance instance = zeno::cli::buildInstance(parsed);
    if(!file)
    {
        zeno::writeDataFile(std::cout, instance);
        return 0;
    }
    auto out = openOutput(*file);
    zeno::writeDataFile(out, instance);
    return 0;
}
} // namespace

int main(int argc, char** argv)
{
    try
    {
        std::vector<std::string> args(argv + 1, argv + argc);
        if(std::ranges::any_of(args, [](const std::string& a) { return a == "-h" || a == "--help"; }))
        {
            std::cout << kUsage << zeno::cli::instanceOptionsHelp() << kSolverHelp;
            return 0;
        }
        std::string command = "front";
        if(!args.empty() && (args.front() == "front" || args.front() == "check" || args.front() == "graph" || args.front() == "pddl" || args.front() == "generate"))
        {
            command = args.front();
            args.erase(args.begin());
        }
        if(command == "check")
            return runCheck(args);
        if(command == "graph")
            return runGraph(args);
        if(command == "pddl")
            return runPddl(args);
        if(command == "generate")
            return runGenerate(args);
        return runFront(args);
    }
    catch(const std::exception& e)
    {
        std::cerr << "zeno: " << e.what() << "\n";
        return 1;
    }
}
