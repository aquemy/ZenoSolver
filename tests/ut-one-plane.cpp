// Unit tests of the one-plane route (Corollary 5.18 of doc/theory/exact-front.md,
// zeno::solveOnePlane): with one plane and central flights that satisfy the hub
// triangles through C_I (H), solveBracket returns the front of the odd
// multisets of 2t - 1 landings, exact whatever dbar; its certificate has the
// kind `odd` and the token H, zeno::checkCertificate accepts it, and rejects
// its mutants. Without (H), or with two planes, the route is not taken.
#include <zeno/certificate.hpp>
#include <zeno/flights.hpp>
#include <zeno/no_handover.hpp>
#include <zeno/ns.hpp>

#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <random>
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

using Points = std::vector<std::pair<zeno::Cost, zeno::Time>>;

Points asPoints(const zeno::Front& front)
{
    Points out;
    for(const auto& p : front)
        out.emplace_back(p.cost, p.makespan);
    return out;
}

// The front of the odd multisets of s = 2t - 1 landings by enumeration: the
// (cost, weight) Pareto set of the s-multisets, a landing at x weighing
// d_x + dbar_x. By increasing makespan. Shares no code with the library.
Points oddFront(const zeno::Instance& in)
{
    const int s = 2 * in.t - 1;
    Points sets{{0, 0}};
    for(int r = 0; r < s; ++r)
    {
        Points next;
        for(const auto& [c, w] : sets)
            for(int x = 0; x < in.n(); ++x)
                next.emplace_back(c + in.c[at(x)], w + in.d[at(x)] + in.dbar[at(x)]);
        std::ranges::sort(next);
        sets.clear();
        for(const auto& q : next)
            if(sets.empty() || q.second < sets.back().second)
                sets.push_back(q);
    }
    std::ranges::sort(sets, {}, [](const auto& q) { return q.second; });
    return sets;
}

zeno::Certificate roundTrip(const zeno::Certificate& cert)
{
    std::stringstream text;
    zeno::writeCertificate(text, cert);
    return zeno::readCertificate(text);
}

bool mentions(const std::vector<std::string>& errors, const std::string& what)
{
    return std::ranges::any_of(errors, [&](const std::string& e) { return e.find(what) != std::string::npos; });
}

zeno::Time gap(zeno::Time a, zeno::Time b) { return a > b ? a - b : b - a; }

zeno::FlightTable table(int n, auto&& flight)
{
    zeno::FlightTable out(at(n), std::vector<zeno::Time>(at(n), 0));
    for(int i = 0; i < n; ++i)
        for(int j = 0; j < n; ++j)
            if(i != j)
                out[at(i)][at(j)] = flight(i, j);
    return out;
}

// A random non-symmetric instance with one plane. kind 0: the default table;
// 1: the least table that (H) allows, |d_i - d_j|, which ignores dbar; 2: the
// least table that (T) allows.
zeno::Instance randomInstance(std::mt19937& rng, int kind)
{
    zeno::Instance in;
    const int n = std::uniform_int_distribution<int>(1, 4)(rng);
    in.t = std::uniform_int_distribution<int>(1, 4)(rng);
    in.p = 1;
    // Durations from 0, so that some city has d = dbar = 0, and multiples of 3 now and then.
    const zeno::Time unit = std::uniform_int_distribution<int>(0, 3)(rng) == 0 ? 3 : 1;
    std::uniform_int_distribution<zeno::Time> value(0, 9);
    do
    {
        in.d.clear();
        in.dbar.clear();
        in.c.clear();
        for(int i = 0; i < n; ++i)
        {
            in.d.push_back(unit * value(rng));
            in.dbar.push_back(unit * value(rng));
            in.c.push_back(std::uniform_int_distribution<zeno::Cost>(0, 9)(rng));
        }
    } while(in.symmetric());
    if(kind == 1)
        in.central = table(n, [&](int i, int j) { return gap(in.d[at(i)], in.d[at(j)]); });
    if(kind == 2)
        in.central = table(n, [&](int i, int j) { return std::max(gap(in.d[at(i)], in.d[at(j)]), gap(in.dbar[at(i)], in.dbar[at(j)])); });
    return in;
}

void testRoute(std::mt19937& rng)
{
    zeno::SolveOptions options;
    options.plans = true;
    zeno::SolveOptions off = options;
    off.switches.onePlane = false;
    const std::string token = zeno::kHubTrianglesCI;
    check(token == "H", "the token is H");
    int crossed = 0, notA1NS = 0, zeroCity = 0, mutants = 0, weakened = 0, bracketOpen = 0;
    for(int trial = 0; trial < 600; ++trial)
    {
        const zeno::Instance in = randomInstance(rng, trial % 3);
        const std::string name = "trial " + std::to_string(trial);
        const zeno::FlightAssumptions flights = zeno::checkFlights(in);
        crossed += !flights.alignment.aligned;
        notA1NS += !flights.a1ns;
        for(std::size_t i = 0; i < in.d.size(); ++i)
            zeroCity += in.d[i] == 0 && in.dbar[i] == 0;
        check(zeno::hubTrianglesCI(in) && zeno::onePlaneRoute(in), name + ": the table satisfies (H)");
        const zeno::BracketResult result = zeno::solveBracket(in, options);
        check(result.onePlane() && result.exact(), name + ": the one-plane route gives an exact front");
        check(result.assumptions() == std::vector<std::string>{token}, name + ": the result relies on H");
        const Points got = asPoints(result.upper);
        check(got == oddFront(in), name + ": the front of the odd multisets");
        check(result.plans.size() == result.upper.size(), name + ": one plan per point");
        for(std::size_t i = 0; i < result.plans.size(); ++i)
        {
            const zeno::PlanCheck pc = zeno::checkPlan(in, result.plans[i]);
            check(pc.ok && pc.cost == result.upper[i].cost && pc.makespan == result.upper[i].makespan, name + ": plan " + std::to_string(i));
        }
        check(result.work.bound <= result.upper.front().makespan, name + ": the work bound is below the fastest point");
        check(result.fastestRelaxed <= result.upper.front().makespan, name + ": lemma R is below the fastest point");
        for(std::size_t i = 0; i < result.gapBounds.size(); ++i)
            check(result.gapBounds[i].relaxed <= result.upper[i].cost && result.gapBounds[i].roles <= result.upper[i].cost,
                  name + ": lemma R and the role relaxation are lower bounds of gap " + std::to_string(i + 1));
        // The bracket (switch one-plane off) achieves the same points; it may leave gaps unproved.
        const zeno::BracketResult bracket = zeno::solveBracket(in, off);
        check(!bracket.onePlane() || bracket.upper.size() == 0, name + ": switch off, the bracket runs");
        check(asPoints(bracket.upper) == got, name + ": switch off, the same points");
        bracketOpen += !bracket.exact() || !(flights.schedDominated() || std::ranges::all_of(bracket.gapProof, [](zeno::GapProof g) { return g == zeno::GapProof::Relaxed; }));

        // The certificate: version 2, the kind odd everywhere, the token H alone, accepted.
        const zeno::Certificate cert = roundTrip(zeno::makeBracketCertificate(in, result));
        check(cert.version == 2 && cert.assumptions == std::vector<std::string>{token}, name + ": the certificate lists H only");
        check(cert.fastest == zeno::GapBound::Odd && std::ranges::all_of(cert.gaps, [](zeno::GapBound g) { return g == zeno::GapBound::Odd; }),
              name + ": the certificate's kinds are odd");
        zeno::CertificateCheck report = zeno::checkCertificate(cert);
        check(report.ok && report.reliedOdd && report.relied == std::vector<std::string>{token},
              name + ": the certificate is accepted, relying on H" + (report.errors.empty() ? std::string() : ": " + report.errors.front()));

        // Mutants. Without its token.
        zeno::Certificate bad = cert;
        bad.assumptions.clear();
        report = zeno::checkCertificate(bad);
        check(!report.ok && mentions(report.errors, "the odd bound needs assumption H"), name + ": without H, rejected");
        ++mutants;
        // Another token does not replace it.
        for(const char* other : {"T", "A1-NS"})
        {
            bad = cert;
            bad.assumptions = {other};
            report = zeno::checkCertificate(bad);
            check(!report.ok && mentions(report.errors, "the odd bound needs assumption H"), name + ": " + other + " in place of H, rejected");
            ++mutants;
        }
        // Two planes: the bound is not one of two planes, whatever the plans.
        bad = cert;
        bad.instance.p = 2;
        bad.instance.t = std::max(bad.instance.t, 2);
        report = zeno::checkCertificate(bad);
        check(!report.ok && mentions(report.errors, "the odd bound needs one plane"), name + ": two planes, rejected");
        ++mutants;
        // A cheaper or a faster point, at every point.
        for(std::size_t i = 0; i < cert.front.size(); ++i)
        {
            if(cert.front[i].cost > 0)
            {
                bad = cert;
                --bad.front[i].cost;
                check(!zeno::checkCertificate(bad).ok, name + ": a lower cost at point " + std::to_string(i + 1) + ", rejected");
                ++mutants;
            }
            if(cert.front[i].makespan > 0)
            {
                bad = cert;
                --bad.front[i].makespan;
                check(!zeno::checkCertificate(bad).ok, name + ": a lower makespan at point " + std::to_string(i + 1) + ", rejected");
                ++mutants;
            }
        }
        // A point dropped, with its plan and a gap.
        for(std::size_t i = 0; i < cert.front.size() && cert.front.size() > 1; ++i)
        {
            bad = cert;
            bad.front.erase(bad.front.begin() + static_cast<std::ptrdiff_t>(i));
            bad.plans.erase(bad.plans.begin() + static_cast<std::ptrdiff_t>(i));
            bad.gaps.pop_back();
            bad.multipliers.pop_back();
            bad.gapPrices.pop_back();
            check(!zeno::checkCertificate(bad).ok, name + ": point " + std::to_string(i + 1) + " dropped, rejected");
            ++mutants;
        }
        // A gap weakened to lemma R: accepted only if lemma R reaches the cost, as the solver recorded it.
        for(std::size_t i = 0; i < cert.gaps.size(); ++i)
        {
            bad = cert;
            bad.gaps[i] = zeno::GapBound::Relaxed;
            check(zeno::checkCertificate(bad).ok == (result.gapBounds[i].relaxed >= cert.front[i].cost),
                  name + ": gap " + std::to_string(i + 1) + " as relaxed is accepted iff lemma R reaches the cost");
            ++weakened;
        }
    }
    check(crossed > 100 && notA1NS > 100 && zeroCity > 0 && bracketOpen > 0, "the sample has crossed instances, tables that violate (A1-NS), a city of "
                                                                             "d = dbar = 0, and instances whose bracket is not certified");
    std::cout << "ut-one-plane: 600 one-plane fronts equal the enumeration (" << crossed << " crossed, " << notA1NS << " violating (A1-NS), " << bracketOpen
              << " that the bracket does not certify); " << mutants << " mutants rejected, " << weakened << " weakened gaps judged\n";
}

// Without (H), or with two planes, the route is not taken.
void testOffRoute()
{
    zeno::SolveOptions options;
    options.plans = true;
    // Example 5.10 of the theory note with one plane: d = (1, 3), dbar = (3, 1), a central flight of 2.
    zeno::Instance in;
    in.d = {1, 3};
    in.dbar = {3, 1};
    in.c = {6, 1};
    in.t = 3;
    in.p = 1;
    in.central = zeno::FlightTable{{0, 2}, {2, 0}};
    check(zeno::onePlaneRoute(in), "example 5.10, one plane: (H) holds");
    zeno::BracketResult result = zeno::solveBracket(in, options);
    check(result.onePlane() && asPoints(result.upper) == oddFront(in), "example 5.10, one plane: the front of the odd multisets");
    check(zeno::checkCertificate(roundTrip(zeno::makeBracketCertificate(in, result))).ok, "example 5.10, one plane: certificate accepted");
    // A central flight of 1 < |d_1 - d_2| = 2 violates (H): the bracket runs, and nothing is certified by `odd`.
    in.central = zeno::FlightTable{{0, 1}, {1, 0}};
    check(!zeno::hubTrianglesCI(in) && !zeno::onePlaneRoute(in), "a flight of 1 violates (H)");
    result = zeno::solveBracket(in, options);
    check(!result.onePlane() && result.fastestProof != zeno::GapProof::Odd &&
              std::ranges::none_of(result.gapProof, [](zeno::GapProof g) { return g == zeno::GapProof::Odd; }),
          "without (H): no odd bound");
    bool threw = false;
    try
    {
        (void)zeno::solveOnePlane(in, options);
    }
    catch(const std::invalid_argument&)
    {
        threw = true;
    }
    check(threw, "without (H): solveOnePlane refuses the instance");
    // Two planes: the bracket, even under (H).
    in.central = zeno::FlightTable{{0, 2}, {2, 0}};
    in.p = 2;
    check(!zeno::onePlaneRoute(in), "two planes: off the route");
    result = zeno::solveBracket(in, options);
    check(!result.onePlane(), "two planes: the bracket runs");
}
} // namespace

int main()
{
    std::mt19937 rng(20261203);
    testRoute(rng);
    testOffRoute();
    if(failures > 0)
    {
        std::cerr << failures << " failure(s)\n";
        return EXIT_FAILURE;
    }
    std::cout << "all one-plane tests passed\n";
    return EXIT_SUCCESS;
}
