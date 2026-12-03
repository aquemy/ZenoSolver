// Unit tests of the aligned route (Theorem 5.12 of doc/theory/exact-front.md):
// the detection of aligned durations and of the hub triangles (T), the
// certificates that list T+AL, and the reference checker's branch for them.
#include <zeno/certificate.hpp>
#include <zeno/flights.hpp>
#include <zeno/ns.hpp>

#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace
{
int failures = 0;

void check(bool ok, const std::string& what)
{
    if(!ok)
    {
        if(++failures <= 20)
            std::cerr << "FAIL: " << what << "\n";
    }
}

std::size_t at(int v) { return static_cast<std::size_t>(v); }

bool mentions(const std::vector<std::string>& errors, const std::string& text)
{
    return std::ranges::any_of(errors, [&](const std::string& e) { return e.find(text) != std::string::npos; });
}

zeno::Instance instance(std::vector<zeno::Time> d, std::vector<zeno::Time> dbar, std::vector<zeno::Cost> c, int t, int p)
{
    zeno::Instance in;
    in.d = std::move(d);
    in.dbar = std::move(dbar);
    in.c = std::move(c);
    in.t = t;
    in.p = p;
    return in;
}

/// The central table in which the flight between i < j lasts flight(i, j).
template <class F> zeno::FlightTable table(int n, F flight)
{
    zeno::FlightTable t(at(n), std::vector<zeno::Time>(at(n), 0));
    for(int i = 0; i < n; ++i)
        for(int j = i + 1; j < n; ++j)
            t[at(i)][at(j)] = t[at(j)][at(i)] = flight(i, j);
    return t;
}

zeno::Time gap(zeno::Time a, zeno::Time b) { return a > b ? a - b : b - a; }

/// The definition, pair by pair.
std::int64_t crossedPairs(const std::vector<zeno::Time>& d, const std::vector<zeno::Time>& dbar)
{
    std::int64_t count = 0;
    for(std::size_t x = 0; x < d.size(); ++x)
        for(std::size_t y = 0; y < d.size(); ++y)
            count += d[x] < d[y] && dbar[y] < dbar[x];
    return count;
}

// checkAlignment against the definition: the number of crossed pairs, and a
// witness that is a crossed pair.
void testAlignment(std::mt19937& rng)
{
    const auto expect = [](std::vector<zeno::Time> d, std::vector<zeno::Time> dbar, std::int64_t pairs, const std::string& what) {
        const zeno::Alignment al = zeno::checkAlignment(d, dbar);
        check(al.crossedPairs == pairs && al.aligned == (pairs == 0), what + ": " + std::to_string(al.crossedPairs) + " crossed pairs, expected " + std::to_string(pairs));
        if(pairs == 0)
            check(al.x == -1 && al.y == -1, what + ": no witness when aligned");
        else
            check(al.x >= 0 && al.y >= 0 && d[at(al.x)] < d[at(al.y)] && dbar[at(al.y)] < dbar[at(al.x)], what + ": the witness is a crossed pair");
    };
    expect({1, 3}, {3, 1}, 1, "Example 5.10");
    expect({3, 1}, {1, 3}, 1, "Example 5.10, cities exchanged");
    expect({1, 3}, {2, 5}, 0, "same order at both hubs");
    expect({4, 7, 9}, {4, 7, 9}, 0, "symmetric durations");
    expect({2, 2}, {1, 5}, 0, "equal d: never crossed");
    expect({1, 2}, {4, 4}, 0, "equal dbar: never crossed");
    expect({5}, {9}, 0, "one city");
    expect({}, {}, 0, "no city");
    expect({1, 2, 3}, {3, 2, 1}, 3, "three cities in opposite orders");
    expect({1, 2, 3}, {1, 3, 2}, 1, "one crossed pair of three");
    expect({1, 1, 2, 2}, {5, 6, 3, 6}, 2, "ties in d");
    const zeno::Alignment witness = zeno::checkAlignment({1, 3}, {3, 1});
    check(witness.x == 0 && witness.y == 1, "Example 5.10: the witness is (city 1, city 2), d_1 < d_2 and dbar_2 < dbar_1");

    int crossed = 0;
    for(int trial = 0; trial < 2000; ++trial)
    {
        // Small ranges make ties, and sorting both half of the time makes aligned draws.
        const std::size_t n = std::uniform_int_distribution<std::size_t>(0, trial % 50 == 0 ? 300 : 9)(rng);
        std::uniform_int_distribution<zeno::Time> value(0, trial % 3 == 0 ? 3 : 20);
        std::vector<zeno::Time> d(n), dbar(n);
        for(auto& v : d)
            v = value(rng);
        for(auto& v : dbar)
            v = value(rng);
        if(trial % 2 == 0)
        {
            std::ranges::sort(d);
            std::ranges::sort(dbar);
        }
        const std::int64_t pairs = crossedPairs(d, dbar);
        crossed += pairs > 0;
        expect(d, dbar, pairs, "random durations, trial " + std::to_string(trial));
    }
    check(crossed >= 400 && crossed <= 1600, "the random draws hold aligned and crossed durations");
}

// (T) and the routes of checkFlights on hand-made tables.
void testHubTriangles(std::mt19937& rng)
{
    // d and dbar in the same order: aligned. min(d_1 + d_2, dbar_1 + dbar_2) = 4,
    // and (T) asks for a flight of at least max(|1 - 3|, |2 - 5|) = 3.
    zeno::Instance in = instance({1, 3}, {2, 5}, {6, 1}, 3, 2);
    auto f = zeno::checkFlights(in);
    check(f.a1ns && f.hubTriangles && f.alignment.aligned && f.schedDominated(), "default table: (A1-NS), (T), aligned");
    in.central = zeno::FlightTable{{0, 3}, {3, 0}};
    f = zeno::checkFlights(in);
    check(!f.a1ns && f.hubTriangles && f.shortI == -1 && f.alignment.aligned && f.alignedRoute() && f.schedDominated(),
          "a flight of 3: (T) and aligned, not (A1-NS)");
    in.central = zeno::FlightTable{{0, 2}, {2, 0}};
    f = zeno::checkFlights(in);
    check(!f.a1ns && !f.hubTriangles && f.shortI == 0 && f.shortJ == 1 && f.alignment.aligned && !f.alignedRoute() && !f.schedDominated(),
          "a flight of 2: (T) fails through C_G, neither route");
    in.central = zeno::FlightTable{{0, 4}, {4, 0}};
    f = zeno::checkFlights(in);
    check(f.a1ns && f.hubTriangles && f.schedDominated(), "a flight of 4: (A1-NS) and (T)");

    // Example 5.10: (AΔ), hence (T), but the two cities are crossed.
    zeno::Instance shuttle = instance({1, 3}, {3, 1}, {6, 1}, 3, 2);
    shuttle.central = zeno::FlightTable{{0, 2}, {2, 0}};
    f = zeno::checkFlights(shuttle);
    check(f.triangle && f.hubTriangles && !f.a1ns && !f.alignment.aligned && f.alignment.crossedPairs == 1 && !f.alignedRoute() && !f.schedDominated(),
          "Example 5.10: (AΔ) and (T), one crossed pair, neither route");

    // (T) is weaker than (AΔ): it says nothing on a triangle of three central cities.
    zeno::Instance flat = instance({5, 5, 5}, {5, 5, 5}, {4, 2, 1}, 3, 2);
    flat.central = zeno::FlightTable{{0, 1, 1}, {1, 0, 3}, {1, 3, 0}};
    f = zeno::checkFlights(flat);
    check(!f.triangle && f.hubTriangles, "(T) without (AΔ)");

    // (AΔ) implies (T), and (T) is exactly d_ij >= |d_i - d_j| and |dbar_i - dbar_j|.
    int triangles = 0;
    for(int trial = 0; trial < 400; ++trial)
    {
        const int n = std::uniform_int_distribution<int>(1, 5)(rng);
        std::uniform_int_distribution<zeno::Time> value(0, 9);
        zeno::Instance x;
        x.t = 3;
        x.p = 2;
        for(int i = 0; i < n; ++i)
        {
            x.d.push_back(value(rng));
            x.dbar.push_back(value(rng));
            x.c.push_back(1);
        }
        const bool tight = trial % 2 == 0;
        x.central = table(n, [&](int i, int j) {
            const zeno::Time least = std::max(gap(x.d[at(i)], x.d[at(j)]), gap(x.dbar[at(i)], x.dbar[at(j)]));
            return tight ? std::min(x.d[at(i)] + x.d[at(j)], x.dbar[at(i)] + x.dbar[at(j)]) : std::max<zeno::Time>(0, least + std::uniform_int_distribution<zeno::Time>(-1, 2)(rng));
        });
        x.validate();
        f = zeno::checkFlights(x);
        bool expected = true;
        for(int i = 0; i < n; ++i)
            for(int j = i + 1; j < n; ++j)
                expected = expected && x.centralFlight(i, j) >= gap(x.d[at(i)], x.d[at(j)]) && x.centralFlight(i, j) >= gap(x.dbar[at(i)], x.dbar[at(j)]);
        check(f.hubTriangles == expected, "(T) as defined, trial " + std::to_string(trial));
        check(!f.triangle || f.hubTriangles, "(AΔ) implies (T), trial " + std::to_string(trial));
        check(f.hubTriangles == (f.shortI == -1), "a witness exactly when (T) fails, trial " + std::to_string(trial));
        if(!f.hubTriangles)
            check(f.shortI < f.shortJ && x.centralFlight(f.shortI, f.shortJ) < std::max(gap(x.d[at(f.shortI)], x.d[at(f.shortJ)]), gap(x.dbar[at(f.shortI)], x.dbar[at(f.shortJ)])),
                  "the witness violates (T), trial " + std::to_string(trial));
        check(f.alignment.crossedPairs == crossedPairs(x.d, x.dbar), "checkFlights reports the alignment, trial " + std::to_string(trial));
        triangles += f.triangle;
    }
    check(triangles > 0, "some random table satisfies (AΔ)");
}

zeno::Certificate roundTrip(const zeno::Certificate& cert)
{
    std::stringstream text;
    zeno::writeCertificate(text, cert);
    return zeno::readCertificate(text);
}

bool throwsNoCertificate(const zeno::Instance& in, const zeno::BracketResult& bracket, const std::string& reason)
{
    try
    {
        (void)zeno::makeBracketCertificate(in, bracket);
    }
    catch(const std::invalid_argument& e)
    {
        return std::string(e.what()).find(reason) != std::string::npos;
    }
    return false;
}

// Certificates that rest on Theorem 5.12, and the checker's branch for T+AL.
void testAlignedCertificates()
{
    zeno::SolveOptions options;
    options.plans = true;
    const std::string token = zeno::kAlignedRoute;
    check(token == "T+AL", "the token is T+AL");

    // An aligned instance. Its central flight of 3 satisfies (T) and violates
    // (A1-NS), which asks for 4: only Theorem 5.12 applies.
    zeno::Instance in = instance({1, 3}, {2, 5}, {6, 1}, 3, 2);
    const auto bracket = zeno::solveBracket(in, options);
    check(bracket.exact() && !bracket.assumptions().empty(), "the aligned instance: an exact bracket that needs a bound other than lemma R");
    const zeno::Certificate byA1NS = zeno::makeBracketCertificate(in, bracket);
    check(byA1NS.assumptions == std::vector<std::string>{"A1-NS"}, "default table: the certificate lists A1-NS, as before");
    in.central = zeno::FlightTable{{0, 4}, {4, 0}};
    check(zeno::makeBracketCertificate(in, bracket).assumptions == std::vector<std::string>{"A1-NS"}, "(A1-NS) and (T): the certificate lists A1-NS, not T+AL");
    in.central = zeno::FlightTable{{0, 3}, {3, 0}};
    const zeno::Certificate cert = zeno::makeBracketCertificate(in, bracket);
    check(cert.assumptions == std::vector<std::string>{token}, "(T) and aligned, not (A1-NS): the certificate lists T+AL only");
    check(cert.front == byA1NS.front && cert.gaps == byA1NS.gaps && cert.fastest == byA1NS.fastest, "the two routes certify the same front with the same bounds");

    std::stringstream text;
    zeno::writeCertificate(text, cert);
    check(text.str().find("\nassume T+AL\n") != std::string::npos, "the token is written as T+AL");
    const zeno::Certificate back = zeno::readCertificate(text);
    check(back.assumptions == cert.assumptions && back.front == cert.front && back.gaps == cert.gaps, "T+AL certificate round trip");
    auto report = zeno::checkCertificate(back);
    check(report.ok && report.relied == std::vector<std::string>{token}, "T+AL certificate accepted, relying on T+AL" + (report.errors.empty() ? std::string() : ": " + report.errors.front()));

    // The same certificate with one pair of cities crossed: rejected for that reason.
    zeno::Certificate bad = back;
    bad.instance.dbar = {5, 2};
    report = zeno::checkCertificate(bad);
    check(!report.ok && report.errors.size() == 1 && mentions(report.errors, "assumption T+AL listed for crossed durations: cities 1 and 2 have d 1 < 3 and dbar 5 > 2"),
          "T+AL with a crossed pair is rejected, with the pair");
    // With A1-NS in place of T+AL the crossed durations are not the reason (the plans are: their legs last d and dbar).
    bad.assumptions = {"A1-NS"};
    report = zeno::checkCertificate(bad);
    check(!report.ok && !mentions(report.errors, "crossed"), "A1-NS does not test alignment");

    // Neither token: every bound but lemma R is refused.
    bad = back;
    bad.assumptions.clear();
    report = zeno::checkCertificate(bad);
    check(!report.ok && mentions(report.errors, "needs assumption A1-NS or T+AL"), "roles and balanced bounds with neither A1-NS nor T+AL are rejected");
    for(const auto kind : {zeno::GapBound::Roles, zeno::GapBound::Lagrangian, zeno::GapBound::Balanced, zeno::GapBound::Search})
    {
        bad = back;
        bad.assumptions.clear();
        bad.gaps.front() = kind;
        bad.multipliers.front() = kind == zeno::GapBound::Lagrangian ? std::vector<zeno::Cost>(at(in.n()), 0) : std::vector<zeno::Cost>{};
        report = zeno::checkCertificate(bad);
        check(!report.ok && mentions(report.errors, "gap 1: the ") && mentions(report.errors, " bound needs assumption A1-NS or T+AL"),
              "gap bound " + std::to_string(static_cast<int>(kind)) + " with neither token is rejected");
        bad.assumptions = {token};
        report = zeno::checkCertificate(bad);
        check(!mentions(report.errors, "needs assumption"), "gap bound " + std::to_string(static_cast<int>(kind)) + " is allowed under T+AL");
    }
    bad = back;
    bad.assumptions = {"S"};
    check(!zeno::checkCertificate(bad).ok, "S does not stand for T+AL");
    bad.assumptions = {"T", "AL"};
    report = zeno::checkCertificate(bad);
    check(!report.ok && mentions(report.errors, "unknown assumption 'AL'"), "the second half of the token is an unknown assumption (T is the token of the work bound)");
    bad.assumptions = {"T"};
    report = zeno::checkCertificate(bad);
    check(!report.ok && mentions(report.errors, "needs assumption A1-NS or T+AL"), "T does not stand for T+AL: the roles bound needs A1-NS or T+AL");

    // Both tokens: accepted, and the report relies on A1-NS.
    zeno::Certificate both = back;
    both.assumptions = {"A1-NS", token};
    report = zeno::checkCertificate(roundTrip(both));
    check(report.ok && report.relied == std::vector<std::string>{"A1-NS"}, "A1-NS and T+AL: accepted, relying on A1-NS");

    // (T) fails: neither route, no certificate, and the reason names (T).
    in.central = zeno::FlightTable{{0, 2}, {2, 0}};
    check(throwsNoCertificate(in, bracket, "the central flights violate (T)"), "aligned, (T) violated: no certificate");

    // Example 5.10: crossed durations. Its default table satisfies (A1-NS), so a
    // certificate exists; the same certificate with T+AL in place of A1-NS is
    // rejected, only for the crossed pair.
    zeno::Instance shuttle = instance({1, 3}, {3, 1}, {6, 1}, 3, 2);
    const auto shuttleBracket = zeno::solveBracket(shuttle, options);
    check(shuttleBracket.exact() && !shuttleBracket.assumptions().empty(), "Example 5.10 without its central flight: an exact bracket");
    zeno::Certificate shuttleCert = zeno::makeBracketCertificate(shuttle, shuttleBracket);
    check(shuttleCert.assumptions == std::vector<std::string>{"A1-NS"} && zeno::checkCertificate(shuttleCert).ok, "Example 5.10, default table: an A1-NS certificate, accepted");
    shuttleCert.assumptions = {token};
    report = zeno::checkCertificate(roundTrip(shuttleCert));
    check(!report.ok && report.errors.size() == 1 && mentions(report.errors, "crossed durations: cities 1 and 2 have d 1 < 3 and dbar 3 > 1 (1 crossed pair)"),
          "Example 5.10: the same certificate under T+AL is rejected, for the crossed pair");
    shuttleCert.assumptions = {"A1-NS", token};
    check(!zeno::checkCertificate(shuttleCert).ok, "T+AL listed for crossed durations is rejected next to A1-NS too");
    shuttle.central = zeno::FlightTable{{0, 2}, {2, 0}};
    check(throwsNoCertificate(shuttle, shuttleBracket, "the durations are not aligned"), "Example 5.10 with its central flight: no certificate");
    shuttle.central = zeno::FlightTable{{0, 1}, {1, 0}};
    check(throwsNoCertificate(shuttle, shuttleBracket, "the central flights violate (T) and the durations are not aligned"), "crossed and (T) violated: both reasons");

    // A certificate that uses lemma R only lists nothing, whatever the table.
    // T+AL may be listed without being used; it is still tested.
    const auto relaxedOnly = [&](zeno::Instance x, bool aligned, const std::string& what) {
        x.central = table(x.n(), [](int, int) { return zeno::Time{0}; });
        const auto xBracket = zeno::solveBracket(x, options);
        check(zeno::checkAlignment(x.d, x.dbar).aligned == aligned, what + ": alignment as expected");
        if(!xBracket.exact() || !xBracket.assumptions().empty())
        {
            check(false, what + ": lemma R closes the bracket");
            return;
        }
        zeno::Certificate xCert = zeno::makeBracketCertificate(x, xBracket);
        check(xCert.assumptions.empty() && zeno::checkCertificate(xCert).ok, what + ": no assumption listed, whatever the table");
        xCert.assumptions = {token};
        const auto xReport = zeno::checkCertificate(xCert);
        if(aligned)
            check(xReport.ok && xReport.relied.empty(), what + ": T+AL listed but unused is accepted, relying on nothing");
        else
            check(!xReport.ok && mentions(xReport.errors, "listed for crossed durations"), what + ": T+AL listed for crossed durations is rejected even when unused");
    };
    relaxedOnly(instance({2, 7}, {2, 9}, {8, 19}, 3, 1), true, "aligned, lemma R only");
    relaxedOnly(instance({2, 3, 5}, {2, 5, 3}, {1, 5, 5}, 1, 1), false, "crossed, lemma R only");
}

// Random aligned instances whose table satisfies (T) and violates (A1-NS):
// the certificate lists T+AL and is accepted; crossing two cities, or
// dropping the token, gets it rejected.
void testRandomAlignedCertificates(std::mt19937& rng, int wanted)
{
    zeno::SolveOptions options;
    options.plans = true;
    // The bracket and its T+AL route, also with one plane (switch one-plane:
    // the route of Corollary 5.18 would certify those by the token H).
    options.switches.onePlane = false;
    const std::string token = zeno::kAlignedRoute;
    int written = 0, crossedRejected = 0;
    for(int trial = 0; trial < 4000 && written < wanted; ++trial)
    {
        const int n = std::uniform_int_distribution<int>(2, 4)(rng);
        const int p = std::uniform_int_distribution<int>(1, 3)(rng);
        const int t = p + std::uniform_int_distribution<int>(0, 2)(rng);
        std::uniform_int_distribution<zeno::Time> value(1, 9);
        zeno::Instance in;
        in.t = t;
        in.p = p;
        for(int i = 0; i < n; ++i)
        {
            in.d.push_back(value(rng));
            in.dbar.push_back(value(rng));
            in.c.push_back(std::uniform_int_distribution<zeno::Cost>(0, 9)(rng));
        }
        std::ranges::sort(in.d);
        std::ranges::sort(in.dbar);
        if(in.symmetric())
            continue;
        // The shortest flights (T) allows.
        in.central = table(n, [&](int i, int j) { return std::max(gap(in.d[at(i)], in.d[at(j)]), gap(in.dbar[at(i)], in.dbar[at(j)])); });
        const zeno::FlightAssumptions f = zeno::checkFlights(in);
        check(f.alignedRoute(), "sorted durations and the least (T) table: the aligned route applies");
        if(f.a1ns)
            continue;
        const auto bracket = zeno::solveBracket(in, options);
        if(!bracket.exact() || bracket.assumptions().empty())
            continue;
        ++written;
        const zeno::Certificate cert = roundTrip(zeno::makeBracketCertificate(in, bracket));
        check(cert.assumptions == std::vector<std::string>{token}, "random aligned instance: the certificate lists T+AL only");
        auto report = zeno::checkCertificate(cert);
        check(report.ok && report.relied == std::vector<std::string>{token}, "random T+AL certificate accepted" + (report.errors.empty() ? std::string() : ": " + report.errors.front()));
        zeno::Certificate bad = cert;
        bad.assumptions.clear();
        report = zeno::checkCertificate(bad);
        check(!report.ok && mentions(report.errors, "needs assumption A1-NS or T+AL"), "random T+AL certificate without its token is rejected");
        // Exchange the dbar of two cities that both hubs rank strictly: they become crossed.
        for(int x = 0; x < n; ++x)
            for(int y = x + 1; y < n; ++y)
                if(in.d[at(x)] < in.d[at(y)] && in.dbar[at(x)] < in.dbar[at(y)])
                {
                    bad = cert;
                    std::swap(bad.instance.dbar[at(x)], bad.instance.dbar[at(y)]);
                    report = zeno::checkCertificate(bad);
                    check(!report.ok && report.errors.size() == 1 && mentions(report.errors, "assumption T+AL listed for crossed durations"),
                          "random T+AL certificate with two cities crossed is rejected for it");
                    ++crossedRejected;
                }
    }
    check(written == wanted, "enough random T+AL certificates: " + std::to_string(written) + " of " + std::to_string(wanted));
    check(crossedRejected > 0, "some random certificate was crossed");
    std::cout << "ut-aligned: " << written << " random T+AL certificates checked, " << crossedRejected << " crossed mutants rejected\n";
}
} // namespace

int main(int argc, char** argv)
{
    // ut-aligned [certificates]: the number of random T+AL certificates.
    const int wanted = argc > 1 ? std::atoi(argv[1]) : 60;
    std::mt19937 rng(20261129);
    testAlignment(rng);
    testHubTriangles(rng);
    testAlignedCertificates();
    testRandomAlignedCertificates(rng, wanted);
    if(failures == 0)
        std::cout << "ut-aligned: all checks passed\n";
    else
        std::cerr << failures << " checks failed\n";
    return failures == 0 ? 0 : 1;
}
