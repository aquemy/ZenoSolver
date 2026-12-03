// Tests of the statistics behind zeno --stats-json (doc/stats-json.md).
//
// Symmetric fronts: the relaxation L of every gap and the number of its levels
// where L lies below the front, against the enumeration oracle
// (tests/oracle/partitionEnum.hpp), which shares no code with the library.
// Non-symmetric brackets: the bounds recorded per gap (BracketResult::gapBounds)
// agree with the bound that closed the gap and with its certificate.
#include <zeno/certificate.hpp>
#include <zeno/ns.hpp>
#include <zeno/reduce.hpp>
#include <zeno/solve.hpp>
#include <zeno/stats_json.hpp>

#include "oracle/partitionEnum.hpp"

#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <random>
#include <sstream>
#include <string>
#include <vector>

namespace
{
int failures = 0;

void check(bool ok, const std::string& what)
{
    if(!ok && ++failures <= 20)
        std::cerr << "FAIL: " << what << "\n";
}

std::size_t at(zeno::Time v) { return static_cast<std::size_t>(v); }

std::string describe(const zeno::Instance& in)
{
    std::ostringstream out;
    out << "d=";
    for(auto v : in.d)
        out << v << ",";
    out << " dbar=";
    for(auto v : in.dbar)
        out << v << ",";
    out << " c=";
    for(auto v : in.c)
        out << v << ",";
    out << " t=" << in.t << " p=" << in.p;
    return out.str();
}

zeno::Instance randomSymmetric(std::mt19937& rng)
{
    zeno::Instance in;
    // Small values with zeros, or wide ones with 3 or 4 planes and as many
    // passengers as the oracle allows (as the r* instances of
    // lean/test/instances), where forest gaps are less rare.
    const bool wide = std::uniform_int_distribution<int>(0, 1)(rng) == 1;
    in.p = std::uniform_int_distribution<int>(wide ? 3 : 1, 4)(rng);
    in.t = wide ? (10 + in.p) / 2 : std::uniform_int_distribution<int>(in.p, 7)(rng);
    while(2 * in.t - in.p > 10 && in.t > in.p)
        --in.t;
    const int n = std::uniform_int_distribution<int>(wide ? 3 : 1, wide ? 5 : 4)(rng);
    // Durations share a factor 3 one time in three, so that levels are scaled.
    const zeno::Time scale = std::uniform_int_distribution<int>(0, 2)(rng) == 0 ? 3 : 1;
    std::uniform_int_distribution<int> value(0, 12), zero(0, 9), duration(1, 60), cost(0, 80);
    for(int i = 0; i < n; ++i)
    {
        in.d.push_back(scale * (wide ? duration(rng) : zero(rng) == 0 ? 0 : value(rng) + 1));
        in.c.push_back(wide ? cost(rng) : zero(rng) == 0 ? 0 : value(rng) + 1);
    }
    in.dbar = in.d;
    return in;
}

// symmetricGapStats against the oracle's L and E at every level of every gap.
void testSymmetricGaps(std::mt19937& rng, int trials)
{
    int forestInstances = 0, forestGaps = 0, partial = 0;
    for(int trial = 0; trial < trials; ++trial)
    {
        const zeno::Instance in = randomSymmetric(rng);
        const std::string where = describe(in);
        const zeno::Front front = zeno::solveFront(in).front;
        const auto stats = zeno::symmetricGapStats(in, front);
        const auto kinds = zeno::symmetricGaps(in, front);
        check(stats.size() + 1 == front.size() && kinds.size() == stats.size(), "one record per gap: " + where);
        if(stats.size() + 1 != front.size())
            continue;
        const zeno::ReducedInstance r = zeno::reduce(in);
        const zeno::Time perLevel = r.makespanPerLevel;
        // Oracle levels are half makespans in the instance's units.
        const zeno::Time top = front.back().makespan / 2;
        const oracle::partition::Instance o{in.d, in.c, in.t, in.p};
        const auto E = oracle::partition::levelValues(o, top);
        const auto L = oracle::partition::levelValues(o, top, false);
        bool forest = false;
        for(std::size_t i = 0; i < stats.size(); ++i)
        {
            const auto& g = stats[i];
            const std::string gap = where + " gap " + std::to_string(i + 1);
            const zeno::Time first = front[i].makespan / perLevel, next = front[i + 1].makespan / perLevel;
            check(g.level == next - 1, "the gap's level is T_{i+1} - 1: " + gap);
            check(g.levels == next - first, "the gap's levels: " + gap);
            // Solver level T is oracle level T * g.
            check(g.relaxation == L[at(g.level * r.scale)], "L at the gap's level = oracle (" + std::to_string(g.relaxation) + " vs " +
                                                                   std::to_string(L[at(g.level * r.scale)]) + "): " + gap);
            zeno::Time below = 0;
            for(zeno::Time T = first; T < next; ++T)
            {
                check(E[at(T * r.scale)] == front[i].cost, "E is the gap's cost on its levels: " + gap);
                below += L[at(T * r.scale)] < front[i].cost;
            }
            check(g.levelsBelow == below, "levels with L below the front = oracle (" + std::to_string(g.levelsBelow) + " vs " + std::to_string(below) +
                                              "): " + gap);
            const bool isForest = g.kind == zeno::GapBound::Forest;
            check(isForest == (below > 0), "a forest gap has a level with L below the front: " + gap);
            check(g.kind == kinds[i], "the same kind as symmetricGaps (the certificate): " + gap);
            forest = forest || isForest;
            forestGaps += isForest;
            partial += isForest && below < g.levels;
        }
        forestInstances += forest;
    }
    // The family must exercise the forest path, also with L below the front on
    // part of a gap only.
    check(forestInstances > 0 && partial > 0, "some random instance has a forest gap, and one where L is below the front on part of it");
    std::cout << "symmetric: " << trials << " instances, " << forestInstances << " with a forest gap, " << forestGaps << " forest gaps, " << partial
              << " of them with L below the front on part of the gap only\n";
}

// The recorded bounds explain the proof of every gap of a bracket.
void checkGapBounds(const zeno::Instance& in, const zeno::BracketResult& b, const std::string& where)
{
    check(b.gapBounds.size() == b.gapProof.size(), "one GapBounds per gap: " + where);
    if(b.gapBounds.size() != b.gapProof.size())
        return;
    for(std::size_t i = 0; i < b.gapProof.size(); ++i)
    {
        const zeno::GapBounds& g = b.gapBounds[i];
        const zeno::Cost cost = b.upper[i].cost;
        const std::string gap = where + " gap " + std::to_string(i + 1);
        const bool byLagrange = g.lagrangian && g.lagrangian->value && *g.lagrangian->value >= cost;
        const bool byBalanced = g.balanced && g.balanced->complete && g.balanced->value >= cost;
        const bool bySearch = g.search && g.search->outcome == zeno::GapSearch::Outcome::Closed;
        check(b.gapLower[i] >= std::max(g.relaxed, g.roles), "gapLower >= max(relaxed, roles): " + gap);
        switch(b.gapProof[i])
        {
            case zeno::GapProof::Relaxed: check(g.relaxed >= cost, "relaxed gap: L reaches the cost: " + gap); break;
            case zeno::GapProof::Roles: check(g.relaxed < cost && g.roles >= cost, "roles gap: " + gap); break;
            case zeno::GapProof::Lagrangian: check(g.relaxed < cost && g.roles < cost && byLagrange, "lagrangian gap: " + gap); break;
            case zeno::GapProof::Balanced: check(g.relaxed < cost && g.roles < cost && !byLagrange && byBalanced, "balanced gap: " + gap); break;
            case zeno::GapProof::Search:
                check(g.relaxed < cost && g.roles < cost && !byLagrange && !byBalanced && bySearch, "search gap: " + gap);
                break;
            case zeno::GapProof::Odd: check(b.onePlane() && b.gapLower[i] == cost, "odd gap: the one-plane front: " + gap); break;
            case zeno::GapProof::Open:
            {
                check(g.relaxed < cost && g.roles < cost && !byLagrange && !byBalanced && !bySearch, "open gap: no bound reaches the cost: " + gap);
                // Every bound computed for an open gap went into gapLower.
                zeno::Cost best = std::max(g.relaxed, g.roles);
                if(g.lagrangian && g.lagrangian->value)
                    best = std::max(best, *g.lagrangian->value);
                if(g.balanced && g.balanced->complete)
                    best = std::max(best, g.balanced->value);
                check(b.gapLower[i] == best, "open gap: gapLower is the best bound computed: " + gap);
                const bool complete = g.balanced && g.balanced->complete;
                check((b.openReason[i] == zeno::BracketResult::OpenReason::Unscheduled) == complete, "open reason: " + gap);
                break;
            }
        }
        if(g.balanced && g.balanced->exact())
        {
            // relaxed, roles and lagrangian are lower bounds on the balanced
            // optimum (stats_json.cpp, balanced_below_front, relies on it).
            const zeno::Cost v = g.balanced->value;
            check(g.relaxed <= v && g.roles <= v && (!g.lagrangian || !g.lagrangian->value || *g.lagrangian->value <= v),
                  "relaxed, roles and lagrangian are at most the balanced optimum: " + gap);
            if(v < cost && b.gapProof[i] != zeno::GapProof::Open)
                check(b.gapProof[i] == zeno::GapProof::Search, "a balanced configuration below the cost: only the search closes the gap: " + gap);
        }
    }
    if(b.exact())
    {
        // The certificate lists the same kinds.
        const zeno::Certificate cert = zeno::makeBracketCertificate(in, zeno::solveBracket(in, [] {
            zeno::SolveOptions o;
            o.plans = true;
            return o;
        }()));
        check(cert.gaps.size() == b.gapProof.size(), "certificate gaps: " + where);
        for(std::size_t i = 0; i < std::min(cert.gaps.size(), b.gapProof.size()); ++i)
        {
            const auto kind = cert.gaps[i];
            const auto proof = b.gapProof[i];
            check((kind == zeno::GapBound::Relaxed && proof == zeno::GapProof::Relaxed) || (kind == zeno::GapBound::Roles && proof == zeno::GapProof::Roles) ||
                      (kind == zeno::GapBound::Lagrangian && proof == zeno::GapProof::Lagrangian) ||
                      (kind == zeno::GapBound::Balanced && proof == zeno::GapProof::Balanced) || (kind == zeno::GapBound::Search && proof == zeno::GapProof::Search) ||
                      (kind == zeno::GapBound::Odd && proof == zeno::GapProof::Odd),
                  "certificate kind = gap proof: " + where + " gap " + std::to_string(i + 1));
        }
    }
}

// Proposition 5.7 of the theory note: d = (3, 19), dbar = (3, 11), c = (5, 1),
// t = 7, p = 4. Two gaps are closed by the search only, where the cheapest
// balanced configuration fits by its loads but no schedule finishes in time.
void testHarmfulWaiting()
{
    zeno::Instance in;
    in.d = {3, 19};
    in.dbar = {3, 11};
    in.c = {5, 1};
    in.t = 7;
    in.p = 4;
    const auto b = zeno::solveBracket(in);
    checkGapBounds(in, b, "Proposition 5.7");
    int waiting = 0;
    for(std::size_t i = 0; i < b.gapProof.size(); ++i)
    {
        const auto& g = b.gapBounds[i];
        if(b.gapProof[i] != zeno::GapProof::Search)
            continue;
        ++waiting;
        check(g.balanced && g.balanced->exact() && g.balanced->value < b.upper[i].cost, "Proposition 5.7: the balanced optimum is below the front at a search gap");
        check(g.balanced && g.balanced->scheduledMakespan && *g.balanced->scheduledMakespan >= b.upper[i + 1].makespan,
              "Proposition 5.7: its heuristic schedule does not fit in the gap");
    }
    check(waiting == 2, "Proposition 5.7: two search gaps");

    // Without refinement, the gaps the first two bounds leave open stay open, and nothing else is recorded.
    zeno::SolveOptions none;
    none.refineSeconds = 0;
    const auto open = zeno::solveBracket(in, none);
    checkGapBounds(in, open, "Proposition 5.7, no refinement");
    check(!open.exact(), "Proposition 5.7, no refinement: a bracket");
    for(std::size_t i = 0; i < open.gapBounds.size(); ++i)
    {
        const auto& g = open.gapBounds[i];
        check(!g.lagrangian && !g.balanced && !g.search, "no refinement: nothing attempted beyond relaxed and roles");
        if(open.gapProof[i] == zeno::GapProof::Open)
            check(open.openReason[i] == zeno::BracketResult::OpenReason::Incomplete, "no refinement: open gaps are incomplete");
    }
}

void testRandomBrackets(std::mt19937& rng, int trials)
{
    int refined = 0;
    for(int trial = 0; trial < trials; ++trial)
    {
        zeno::Instance in;
        in.p = std::uniform_int_distribution<int>(1, 3)(rng);
        in.t = std::uniform_int_distribution<int>(in.p, in.p + 3)(rng);
        const int n = std::uniform_int_distribution<int>(1, 3)(rng);
        std::uniform_int_distribution<int> value(0, 12);
        for(int i = 0; i < n; ++i)
        {
            in.d.push_back(value(rng));
            in.dbar.push_back(value(rng));
            in.c.push_back(value(rng));
        }
        const auto b = zeno::solveBracket(in);
        checkGapBounds(in, b, describe(in));
        refined += std::ranges::any_of(b.gapBounds, [](const zeno::GapBounds& g) { return g.balanced.has_value(); });
    }
    check(refined > 0, "some random bracket runs the balanced program");
    std::cout << "non-symmetric: " << trials << " brackets, " << refined << " with a balanced bound\n";
}

// The JSON of the two regimes: one object, with the fields the tests of
// tests/stats read (parsed there with Python's json module).
void testJsonShape()
{
    zeno::Instance sym;
    sym.d = sym.dbar = {6, 10};
    sym.c = {40, 20};
    sym.t = 5;
    sym.p = 2;
    std::ostringstream a;
    zeno::writeStatsJson(a, sym, zeno::solveFront(sym), {"0123abc", true});
    const std::string s = a.str();
    for(const char* key : {"\"version\": 1", "\"solver\": {\"commit\": \"0123abc\", \"dirty\": true}", "\"relaxation_below_front\"", "\"certified\": true",
                           "\"kind\": \"relaxed\"", "\"levels_relaxation_below\": 0"})
        check(s.find(key) != std::string::npos, std::string("symmetric JSON has ") + key);
    check(s.front() == '{' && s.substr(s.size() - 2) == "}\n", "symmetric JSON is one object");

    zeno::Instance ns;
    ns.d = {3, 19};
    ns.dbar = {3, 11};
    ns.c = {5, 1};
    ns.t = 7;
    ns.p = 4;
    std::ostringstream b;
    zeno::writeStatsJson(b, ns, zeno::solveBracket(ns));
    const std::string t = b.str();
    check(t.find("\"solver\"") == std::string::npos, "no commit, no solver field");
    for(const char* key : {"\"kind\": \"search\"", "\"balanced_below_front\": true", "\"outcome\": \"closed\"", "\"route\": \"A1-NS\""})
        check(t.find(key) != std::string::npos, std::string("non-symmetric JSON has ") + key);
}
} // namespace

int main(int argc, char** argv)
{
    // ut-stats [trials]: random instances per differential test.
    const int trials = argc > 1 ? std::atoi(argv[1]) : 400;
    std::mt19937 rng(20261130);
    testSymmetricGaps(rng, trials);
    testHarmfulWaiting();
    testRandomBrackets(rng, trials / 2);
    testJsonShape();
    if(failures == 0)
        std::cout << "ut-stats: all checks passed\n";
    else
        std::cerr << failures << " checks failed\n";
    return failures == 0 ? 0 : 1;
}
