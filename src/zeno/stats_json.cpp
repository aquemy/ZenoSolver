#include <zeno/stats_json.hpp>

#include <zeno/certificate.hpp>
#include <zeno/flights.hpp>

#include <algorithm>
#include <cmath>
#include <concepts>
#include <cstdint>
#include <cstdio>
#include <limits>
#include <ostream>
#include <stdexcept>
#include <string>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace zeno
{
namespace
{
/// A JSON value, enough for the statistics. Objects keep their keys in order.
class Json
{
public:
    using Array = std::vector<Json>;
    using Object = std::vector<std::pair<std::string, Json>>;

    Json() = default; // null
    Json(std::nullptr_t) {}
    Json(bool b)
        : v_(b) {}
    template<std::integral I>
        requires(!std::same_as<I, bool>)
    Json(I i)
        : v_(static_cast<std::int64_t>(i))
    {
        if constexpr(std::is_unsigned_v<I>)
            if(i > static_cast<std::make_unsigned_t<std::int64_t>>(std::numeric_limits<std::int64_t>::max()))
                throw std::overflow_error("writeStatsJson: counter out of range");
    }
    Json(double d)
        : v_(d) {}
    Json(std::string s)
        : v_(std::move(s)) {}
    Json(const char* s)
        : v_(std::string(s)) {}
    Json(Array a)
        : v_(std::move(a)) {}
    Json(Object o)
        : v_(std::move(o)) {}

    void write(std::ostream& out, int indent = 0) const
    {
        std::visit([&](const auto& v) { put(out, v, indent); }, v_);
    }

private:
    [[nodiscard]] bool scalar() const { return !std::holds_alternative<Array>(v_) && !std::holds_alternative<Object>(v_); }

    static void put(std::ostream& out, std::nullptr_t, int) { out << "null"; }
    static void put(std::ostream& out, bool b, int) { out << (b ? "true" : "false"); }
    static void put(std::ostream& out, std::int64_t i, int) { out << i; }
    static void put(std::ostream& out, double d, int)
    {
        if(!std::isfinite(d))
        {
            out << "null";
            return;
        }
        char buffer[32];
        std::snprintf(buffer, sizeof buffer, "%.9g", d);
        out << buffer;
    }
    static void put(std::ostream& out, const std::string& s, int)
    {
        out << '"';
        for(char ch : s)
        {
            const auto u = static_cast<unsigned char>(ch);
            if(ch == '"' || ch == '\\')
                out << '\\' << ch;
            else if(u < 0x20)
            {
                char buffer[8];
                std::snprintf(buffer, sizeof buffer, "\\u%04x", static_cast<unsigned>(u));
                out << buffer;
            }
            else
                out << ch;
        }
        out << '"';
    }
    // A container of scalars goes on one line, any other one element per line.
    template<class Container, class Item>
    static void putContainer(std::ostream& out, const Container& items, int indent, char open, char close, Item item)
    {
        const bool flat = std::ranges::all_of(items, [](const auto& e) { return value(e).scalar(); });
        out << open;
        bool first = true;
        for(const auto& e : items)
        {
            out << (first ? "" : ",");
            if(flat)
                out << (first ? "" : " ");
            else
                out << "\n" << std::string(static_cast<std::size_t>(indent + 2), ' ');
            item(e);
            first = false;
        }
        if(!flat && !items.empty())
            out << "\n" << std::string(static_cast<std::size_t>(indent), ' ');
        out << close;
    }
    static const Json& value(const Json& j) { return j; }
    static const Json& value(const std::pair<std::string, Json>& kv) { return kv.second; }
    static void put(std::ostream& out, const Array& a, int indent)
    {
        putContainer(out, a, indent, '[', ']', [&](const Json& e) { e.write(out, indent + 2); });
    }
    static void put(std::ostream& out, const Object& o, int indent)
    {
        putContainer(out, o, indent, '{', '}', [&](const std::pair<std::string, Json>& kv) {
            put(out, kv.first, 0);
            out << ": ";
            kv.second.write(out, indent + 2);
        });
    }

    std::variant<std::nullptr_t, bool, std::int64_t, double, std::string, Array, Object> v_;
};

/// A cost, or "inf" for +infinity (JSON has no infinity).
Json cost(Cost c) { return isInf(c) ? Json("inf") : Json(c); }

Json point(const FrontPoint& p) { return Json::Object{{"cost", cost(p.cost)}, {"makespan", p.makespan}}; }

Json front(const Front& f)
{
    Json::Array points;
    for(const auto& p : f)
        points.push_back(point(p));
    return points;
}

/// The fields every run shares: the schema version, the build, the instance,
/// and the counters of `zeno --stats` with their meanings.
Json::Object head(const Instance& instance, const SolveStats& s, const BuildInfo& build)
{
    Json::Object o;
    o.emplace_back("version", kStatsJsonVersion);
    if(!build.commit.empty())
        o.emplace_back("solver", Json::Object{{"commit", build.commit}, {"dirty", build.dirty}});
    o.emplace_back("instance", Json::Object{{"n", instance.n()},
                                            {"t", instance.t},
                                            {"p", instance.p},
                                            {"s", instance.landings()},
                                            {"symmetric", instance.symmetric()},
                                            {"central_table", instance.central.has_value()}});
    o.emplace_back("levels", Json::Object{{"lowest", s.lowestLevel},
                                          {"highest", s.highestLevel},
                                          {"count", s.levels},
                                          {"gcd", s.scale},
                                          {"makespan_per_level", instance.symmetric() ? 2 * s.scale : s.scale}});
    o.emplace_back("cities", s.reducedCities);
    o.emplace_back("q_max", s.maxTree);
    o.emplace_back("settled", Json::Object{{"bracket", s.closedByBracket},
                                           {"pairs", s.closedByPairs},
                                           {"chains", s.closedByChains},
                                           {"monotone", s.closedByMonotonicity},
                                           {"exact", s.exactCalls}});
    o.emplace_back("work", Json::Object{{"states", s.work.states}, {"relaxations", s.work.relaxations}});
    o.emplace_back("seconds", Json::Object{{"table", s.secondsTable},
                                           {"bracket", s.secondsBracket},
                                           {"chains", s.secondsChains},
                                           {"exact", s.secondsExact},
                                           {"plans", s.secondsPlans}});
    return o;
}

const char* proofName(GapProof proof)
{
    switch(proof)
    {
        case GapProof::Open: return "open";
        case GapProof::Relaxed: return "relaxed";
        case GapProof::Roles: return "roles";
        case GapProof::Lagrangian: return "lagrangian";
        case GapProof::Search: return "search";
        case GapProof::Balanced: return "balanced";
        case GapProof::Odd: return "odd";
    }
    return "?";
}

const char* outcomeName(GapSearch::Outcome outcome)
{
    switch(outcome)
    {
        case GapSearch::Outcome::Closed: return "closed";
        case GapSearch::Outcome::Found: return "found";
        case GapSearch::Outcome::Incomplete: return "incomplete";
    }
    return "?";
}

/// Whether the cheapest balanced role configuration at the gap's level costs
/// less than `below`: true or false when the computed bounds establish it,
/// null otherwise. relaxed, roles and lagrangian are lower bounds on it.
Json balancedBelow(const GapBounds& g, Cost below)
{
    if(g.relaxed >= below || g.roles >= below || (g.lagrangian && g.lagrangian->value && *g.lagrangian->value >= below))
        return false;
    if(g.balanced && g.balanced->complete)
    {
        if(g.balanced->exact())
            return g.balanced->value < below;
        if(g.balanced->target >= below) // the optimum is at least the target
            return false;
    }
    return nullptr;
}
} // namespace

void writeStatsJson(std::ostream& out, const Instance& instance, const SolveResult& result, const BuildInfo& build, unsigned threads)
{
    if(!instance.symmetric())
        throw std::invalid_argument("writeStatsJson: a SolveResult is for symmetric instances");
    if(result.front.empty())
        throw std::invalid_argument("writeStatsJson: empty front");
    Json::Object o = head(instance, result.stats, build);
    const FlightAssumptions flights = checkFlights(instance);
    // As zeno reports it on stderr: forest gaps are sound under (A1) or (AΔ),
    // and the default table satisfies (A1).
    const bool forestSound = !instance.central || flights.exactSymmetric();
    const std::vector<SymmetricGapStats> gaps = symmetricGapStats(instance, result.front, threads);
    std::size_t forest = 0;
    Time levelsBelow = 0;
    Json::Array records, uncertified;
    for(std::size_t i = 0; i < gaps.size(); ++i)
    {
        const SymmetricGapStats& g = gaps[i];
        const bool below = g.kind == GapBound::Forest;
        const bool certified = !below || forestSound;
        forest += below;
        levelsBelow += g.levelsBelow;
        if(!certified)
            uncertified.push_back(i);
        records.push_back(Json::Object{{"makespan_interval", Json::Array{result.front[i].makespan, result.front[i + 1].makespan}},
                                       {"cost_to_beat", cost(result.front[i].cost)},
                                       {"level", g.level},
                                       {"kind", below ? "forest" : "relaxed"},
                                       {"certified", certified},
                                       {"relaxation", cost(g.relaxation)},
                                       {"relaxation_below_front", below},
                                       {"levels", g.levels},
                                       {"levels_relaxation_below", g.levelsBelow}});
    }
    o.emplace_back("gap_proofs", Json::Object{{"relaxed", gaps.size() - forest}, {"forest", forest}});
    o.emplace_back("flights", Json::Object{{"central_table", instance.central.has_value()},
                                           {"a1", flights.a1},
                                           {"triangle", flights.triangle},
                                           {"route", flights.a1 ? "A1" : flights.triangle ? "AD" : "none"}});
    o.emplace_back("front", front(result.front));
    o.emplace_back("certified", uncertified.empty());
    o.emplace_back("uncertified_gaps", std::move(uncertified));
    o.emplace_back("fastest", Json::Object{{"makespan", result.front.front().makespan},
                                           {"lower_bound", result.front.front().makespan},
                                           {"kind", "closed"},
                                           {"certified", true}});
    o.emplace_back("relaxation_below_front", Json::Object{{"gaps", forest}, {"levels", levelsBelow}});
    o.emplace_back("gaps", std::move(records));
    Json(std::move(o)).write(out);
    out << "\n";
}

void writeStatsJson(std::ostream& out, const Instance& instance, const BracketResult& result, const BuildInfo& build)
{
    if(result.upper.empty())
        throw std::invalid_argument("writeStatsJson: empty bracket");
    const std::size_t gaps = result.gapProof.size();
    if(result.gapLower.size() != gaps || result.gapBounds.size() != gaps || result.openReason.size() != gaps || result.upper.size() != gaps + 1)
        throw std::invalid_argument("writeStatsJson: inconsistent bracket");
    Json::Object o = head(instance, result.stats, build);
    // The verdicts of zeno's stderr report (runBracket): every bound but lemma
    // R needs every plan to be weakly dominated by a scheduled configuration.
    const FlightAssumptions flights = checkFlights(instance);
    const bool dominated = flights.schedDominated();
    // GapProof::Odd comes from solveOnePlane alone, which requires (H).
    const auto proved = [&](GapProof proof) {
        return proof == GapProof::Relaxed || proof == GapProof::Odd || (dominated && proof != GapProof::Open);
    };
    // A gap the bracket certified by prices (Proposition 3.8, under (T)).
    const auto byPrice = [&](std::size_t i) { return i < result.gapPrice.size() && result.gapPrice[i].has_value(); };
    // Prices verified on the listed central flights (switch price-central).
    const auto onListed = [&](std::size_t i) { return i < result.gapPriceCentral.size() && result.gapPriceCentral[i] != 0; };
    const auto priceRecord = [&](const PriceProof& proof, bool costs, bool listed) {
        const PriceEvaluation e = evaluatePrice(instance, proof, costs, listed ? result.priceCentral : std::vector<CentralEntry>{});
        return Json::Object{{"level", proof.level},
                            {"denominator", proof.q},
                            {"prices", proof.prices.size()},
                            {"bound", costs ? cost(e.bound) : Json()},
                            {"central", listed}};
    };
    // The fastest point, as zeno's stderr report decides it (runBracket): by
    // the bracket's bound when it reaches the fastest plan and holds for these
    // flights, by the work bound W (Proposition 3.7), which needs no
    // assumption, or by prices. The lower bound is the larger of the two
    // first that hold.
    const Time fastestMakespan = result.upper.front().makespan;
    const bool fastestReached = result.fastestLower == fastestMakespan;
    const bool fastestByBounds = fastestReached && proved(result.fastestProof);
    const bool fastestByWork = result.fastestByWork();
    const bool fastestByPrice = result.fastestPrice.has_value();
    const bool fastest = fastestByBounds || fastestByWork || fastestByPrice;
    const Time bracketBound = proved(result.fastestProof) ? result.fastestLower : result.fastestRelaxed;
    const Time fastestBound = std::max(bracketBound, result.work.bound);

    // A tree of case splits given with --splits (Theorem 8.15): its level, its cases and its bound.
    const auto splitRecord = [&](const SplitProof& proof) {
        const SplitEvaluation e = evaluateSplit(instance, proof);
        return Json::Object{{"level", proof.level}, {"cases", e.leaves}, {"depth", e.depth}, {"bound", cost(e.bound)}};
    };
    Json::Object byProof;
    for(GapProof proof : {GapProof::Open, GapProof::Relaxed, GapProof::Roles, GapProof::Lagrangian, GapProof::Balanced, GapProof::Search, GapProof::Odd})
        byProof.emplace_back(proofName(proof), static_cast<std::size_t>(std::ranges::count(result.gapProof, proof)));
    o.emplace_back("gap_proofs", std::move(byProof));
    o.emplace_back("flights", Json::Object{{"central_table", instance.central.has_value()},
                                           {"a1_ns", flights.a1ns},
                                           {"hub_triangles", flights.hubTriangles},
                                           {"aligned", flights.alignment.aligned},
                                           {"crossed_pairs", flights.alignment.crossedPairs},
                                           {"route", dominated ? (flights.a1ns ? "A1-NS" : kAlignedRoute) : "none"}});
    o.emplace_back("front", front(result.upper));

    Json::Array records, uncertified;
    for(std::size_t i = 0; i < gaps; ++i)
    {
        const GapBounds& g = result.gapBounds[i];
        const Cost below = result.upper[i].cost;
        const bool certified = proved(result.gapProof[i]) || byPrice(i) || result.bySplit(i);
        if(!certified)
            uncertified.push_back(i);
        Json lagrangian, balanced, search;
        if(g.lagrangian)
            lagrangian = Json::Object{{"target", cost(g.lagrangian->target)},
                                      {"value", g.lagrangian->value ? cost(*g.lagrangian->value) : Json()}};
        if(g.balanced)
            balanced = Json::Object{{"target", cost(g.balanced->target)},
                                    {"complete", g.balanced->complete},
                                    {"exact", g.balanced->exact()},
                                    {"value", g.balanced->complete ? cost(g.balanced->value) : Json()},
                                    {"schedule_makespan", g.balanced->scheduledMakespan ? Json(*g.balanced->scheduledMakespan) : Json()}};
        if(g.search)
            search = Json::Object{{"outcome", outcomeName(g.search->outcome)}, {"configurations", g.search->configurations}};
        Json reason;
        if(result.gapProof[i] == GapProof::Open && !byPrice(i) && !result.bySplit(i))
            reason = result.openReason[i] == BracketResult::OpenReason::Unscheduled ? "unscheduled" : "incomplete";
        records.push_back(Json::Object{{"makespan_interval", Json::Array{result.upper[i].makespan, result.upper[i + 1].makespan}},
                                       {"cost_to_beat", cost(below)},
                                       {"level", (result.upper[i + 1].makespan - 1) / result.stats.scale},
                                       {"kind", byPrice(i) ? (onListed(i) ? "price-central" : "price") : result.bySplit(i) && !proved(result.gapProof[i]) ? "split" : proofName(result.gapProof[i])},
                                       {"certified", certified},
                                       {"lower_bound", cost(result.gapLower[i])},
                                       {"bounds", Json::Object{{"relaxed", cost(g.relaxed)},
                                                               {"roles", cost(g.roles)},
                                                               {"lagrangian", std::move(lagrangian)},
                                                               {"balanced", std::move(balanced)},
                                                               {"search", std::move(search)}}},
                                       {"balanced_below_front", balancedBelow(g, below)},
                                       {"price", byPrice(i) ? Json(priceRecord(*result.gapPrice[i], true, onListed(i))) : Json()},
                                       {"split", result.bySplit(i) ? Json(splitRecord(*result.gapSplit[i])) : Json()},
                                       {"open_reason", std::move(reason)}});
    }
    // The verdict of standard error: exact when the bounds close and a
    // certificate can state it (noCertificateReason).
    const bool closedByBounds = fastest && uncertified.empty();
    o.emplace_back("certified", closedByBounds && !noCertificateReason(instance, result));
    o.emplace_back("closed_by_bounds", closedByBounds);
    o.emplace_back("uncertified_gaps", std::move(uncertified));
    o.emplace_back("fastest", Json::Object{{"makespan", fastestMakespan},
                                           {"lower_bound", fastestBound},
                                           {"kind", fastestByBounds  ? std::string(proofName(result.fastestProof))
                                                    : fastestByWork  ? std::string("work")
                                                    : fastestByPrice ? std::string(result.fastestPriceCentral ? "price-central" : "price")
                                                                     : std::string("open")},
                                           {"certified", fastest},
                                           {"bracket_bound", bracketBound},
                                           {"lemma_r", result.fastestRelaxed},
                                           {"work_bound", Json::Object{{"phi", result.work.phi},
                                                                       {"hub_phi", result.work.hubPhi},
                                                                       {"bound", result.work.bound},
                                                                       {"hub_bound", result.work.hubBound},
                                                                       {"certifies", fastestByWork},
                                                                       {"needed", fastestByWork && !fastestByBounds}}},
                                           {"price", fastestByPrice ? Json(priceRecord(*result.fastestPrice, false, result.fastestPriceCentral)) : Json()}});
    const auto& ps = result.price;
    o.emplace_back("price_search", Json::Object{{"searched", ps.searched},
                                                {"gaps_tried", ps.gapsTried},
                                                {"gaps_certified", ps.gapsCertified},
                                                {"gaps_skipped", ps.gapsSkipped},
                                                {"fastest_tried", ps.fastestTried},
                                                {"fastest_certified", ps.fastestCertified},
                                                {"fastest_skipped", ps.fastestSkipped},
                                                {"out_of_time", ps.outOfTime},
                                                {"iterations", ps.iterations},
                                                {"evaluations", ps.evaluations},
                                                {"program_searches", ps.programSearches},
                                                {"program_certified", ps.programCertified},
                                                {"program_without_prices", ps.programWithoutPrices},
                                                {"program_unfinished", ps.programUnfinished},
                                                {"pivots", ps.pivots},
                                                {"seconds", ps.seconds}});
    Json::Array listedFlights;
    for(const CentralEntry& e : result.priceCentral)
        listedFlights.push_back(Json::Array{e.i + 1, e.j + 1, e.duration});
    o.emplace_back("price_central", Json::Object{{"searched", ps.centralSearched},
                                                 {"gaps_tried", ps.centralGapsTried},
                                                 {"gaps_certified", ps.centralGapsCertified},
                                                 {"fastest_tried", ps.centralFastestTried},
                                                 {"fastest_certified", ps.centralFastestCertified},
                                                 {"pivots", ps.centralPivots},
                                                 {"evaluations", ps.centralEvaluations},
                                                 {"list_evaluations", ps.centralListEvaluations},
                                                 {"pairs", ps.centralPairs},
                                                 {"listed_for_bounds", ps.centralListed},
                                                 {"flights", std::move(listedFlights)},
                                                 {"seconds", ps.centralSeconds}});
    Json::Array runPoints, centralPoints;
    for(std::size_t i = 0; i < result.runPoint.size(); ++i)
        if(result.runPoint[i])
            runPoints.push_back(i);
    for(std::size_t i = 0; i < result.centralFlights.size(); ++i)
        if(result.centralFlights[i])
            centralPoints.push_back(i);
    const auto& rs = result.run;
    o.emplace_back("run_configurations", Json::Object{{"applied", rs.applied},
                                                      {"timetables", rs.timetables},
                                                      {"complete", rs.complete},
                                                      {"route_cities", rs.routeCities},
                                                      {"rejected", rs.rejected},
                                                      {"points", std::move(runPoints)},
                                                      {"central_points", std::move(centralPoints)}});
    Json::Array threadPoints;
    for(std::size_t i = 0; i < result.threadPoint.size(); ++i)
        if(result.threadPoint[i])
            threadPoints.push_back(i);
    const auto& ts = result.thread;
    o.emplace_back("thread_configurations", Json::Object{{"applied", ts.applied},
                                                         {"searched", ts.searched},
                                                         {"fastest_searched", ts.fastestTarget},
                                                         {"gaps_searched", ts.gapTargets},
                                                         {"route_sets", ts.routeSets},
                                                         {"timetables", ts.timetables},
                                                         {"work", ts.work},
                                                         {"complete", ts.complete},
                                                         {"route_cities", ts.routeCities},
                                                         {"sets_cut", ts.setsCut},
                                                         {"work_cut", ts.workCut},
                                                         {"rejected", ts.rejected},
                                                         {"points", std::move(threadPoints)},
                                                         {"seconds", ts.seconds}});
    const auto& fs = result.refinement;
    o.emplace_back("refinement", Json::Object{{"rounds", fs.rounds},
                                              {"lagrangian_runs", fs.lagrangianRuns},
                                              {"lagrangian_iterations", fs.lagrangianIterations},
                                              {"balanced_runs", fs.balancedRuns},
                                              {"balanced_incomplete", fs.balancedIncomplete},
                                              {"balanced_timed_out", fs.balancedTimedOut},
                                              {"schedules", fs.schedules},
                                              {"searches", fs.searches},
                                              {"seconds", Json::Object{{"lagrangian", fs.lagrangianSeconds},
                                                                       {"balanced", fs.balancedSeconds},
                                                                       {"schedule", fs.scheduleSeconds},
                                                                       {"search", fs.searchSeconds},
                                                                       {"total", fs.seconds}}}});
    o.emplace_back("gaps", std::move(records));
    Json(std::move(o)).write(out);
    out << "\n";
}
} // namespace zeno
