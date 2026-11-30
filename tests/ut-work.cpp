// Unit tests of the work bound (Proposition 3.7 of doc/theory/exact-front.md):
// W = ceil((2t - p) Phi / p) with Phi the shortest route from C_I to C_G
// (zeno::workBound), its use on the fastest point of the non-symmetric
// bracket, and the certificate kind `fastest work` with the token T in the
// reference checker.
#include <zeno/certificate.hpp>
#include <zeno/flights.hpp>
#include <zeno/ns.hpp>

#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <limits>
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

zeno::Certificate roundTrip(const zeno::Certificate& cert)
{
    std::stringstream text;
    zeno::writeCertificate(text, cert);
    return zeno::readCertificate(text);
}

std::string firstError(const zeno::CertificateCheck& report) { return report.errors.empty() ? std::string() : ": " + report.errors.front(); }

/// The shortest route from C_I to C_G by Floyd-Warshall over C_I (0), the
/// cities (1..n) and C_G (n + 1), with no flight between the hubs.
zeno::Time shortestRoute(const zeno::Instance& in)
{
    const int n = in.n(), goal = n + 1;
    constexpr zeno::Time inf = std::numeric_limits<zeno::Time>::max() / 4;
    std::vector<std::vector<zeno::Time>> dist(at(n + 2), std::vector<zeno::Time>(at(n + 2), inf));
    for(int a = 0; a <= goal; ++a)
        dist[at(a)][at(a)] = 0;
    for(int i = 1; i <= n; ++i)
    {
        dist[0][at(i)] = dist[at(i)][0] = in.d[at(i - 1)];
        dist[at(goal)][at(i)] = dist[at(i)][at(goal)] = in.dbar[at(i - 1)];
        for(int j = 1; j <= n; ++j)
            if(i != j)
                dist[at(i)][at(j)] = in.centralFlight(i - 1, j - 1);
    }
    for(int k = 0; k <= goal; ++k)
        for(int a = 0; a <= goal; ++a)
            for(int b = 0; b <= goal; ++b)
                dist[at(a)][at(b)] = std::min(dist[at(a)][at(b)], dist[at(a)][at(k)] + dist[at(k)][at(b)]);
    return dist[0][at(goal)];
}

// W = ceil((2t - p) Phi / p).
void testWorkBoundOf()
{
    check(zeno::workBoundOf(4, 3, 2) == 8, "Example 5.10: ceil(4 * 4 / 2) = 8");
    check(zeno::workBoundOf(3, 3, 2) == 6, "ceil(4 * 3 / 2) = 6");
    check(zeno::workBoundOf(5, 4, 3) == 9, "ceil(5 * 5 / 3) = 9, rounded up");
    check(zeno::workBoundOf(7, 2, 2) == 7, "p = t: W = Phi");
    check(zeno::workBoundOf(5, 3, 1) == 25, "one plane: (2t - 1) Phi");
    check(zeno::workBoundOf(0, 4, 3) == 0, "Phi = 0: W = 0");
}

// workBound on fixed instances: Phi, the one-city Phi, W and the potential.
void testFixedInstances()
{
    // Example 5.10: d = (1, 3), dbar = (3, 1), a central flight of 2. The
    // shortest route crosses one city (4), so both forms of W are 8.
    zeno::Instance shuttle = instance({1, 3}, {3, 1}, {6, 1}, 3, 2);
    shuttle.central = zeno::FlightTable{{0, 2}, {2, 0}};
    const zeno::WorkBound w = zeno::workBound(shuttle);
    check(w.phi == 4 && w.hubPhi == 4 && w.bound == 8 && w.hubBound == 8, "Example 5.10: Phi 4, W 8");
    check(w.potential == std::vector<zeno::Time>{1, 3}, "Example 5.10: the potential is the shortest route to each city");

    // A shortcut: C_I -> c1 -> c2 -> C_G lasts 1 + 1 + 1 = 3, a single city 10.
    zeno::Instance shortcut = instance({1, 9}, {9, 1}, {1, 1}, 3, 2);
    shortcut.central = zeno::FlightTable{{0, 1}, {1, 0}};
    const zeno::WorkBound s = zeno::workBound(shortcut);
    check(s.phi == 3 && s.hubPhi == 10 && s.bound == 6 && s.hubBound == 20, "shortcut: Phi 3 through central flights, 10 through one city; W 6, one-city W 20");
    check(s.potential == std::vector<zeno::Time>{1, 2}, "shortcut: the potential (1, 2)");
    check(!zeno::checkFlights(shortcut).hubTriangles, "shortcut: (T) fails");

    // The default table (no central flights given) never shortens a route.
    const zeno::Instance plain = instance({1, 9}, {9, 1}, {1, 1}, 3, 2);
    const zeno::WorkBound q = zeno::workBound(plain);
    check(q.phi == 10 && q.hubPhi == 10 && q.bound == 20, "default table: Phi = min_i (d_i + dbar_i)");
}

// On random instances and tables (some with shortcuts): Phi is the shortest
// route, the potential satisfies the five inequalities of Proposition 3.7,
// Phi <= min_i (d_i + dbar_i) with equality under (T), and W does not exceed
// the makespan of the bracket's fastest plan.
void testRandom(std::mt19937& rng, int trials)
{
    int shortcuts = 0;
    for(int trial = 0; trial < trials; ++trial)
    {
        const int n = std::uniform_int_distribution<int>(1, 5)(rng);
        const int p = std::uniform_int_distribution<int>(1, 3)(rng);
        const int t = p + std::uniform_int_distribution<int>(0, 2)(rng);
        std::uniform_int_distribution<zeno::Time> value(0, 9);
        zeno::Instance in;
        in.t = t;
        in.p = p;
        for(int i = 0; i < n; ++i)
        {
            in.d.push_back(value(rng));
            in.dbar.push_back(value(rng));
            in.c.push_back(std::uniform_int_distribution<zeno::Cost>(0, 9)(rng));
        }
        if(trial % 4 != 0)
        {
            zeno::FlightTable table(at(n), std::vector<zeno::Time>(at(n), 0));
            for(int i = 0; i < n; ++i)
                for(int j = i + 1; j < n; ++j)
                    table[at(i)][at(j)] = table[at(j)][at(i)] = value(rng) * (trial % 4);
            in.central = table;
        }
        const std::string where = "trial " + std::to_string(trial);
        const zeno::WorkBound w = zeno::workBound(in);
        check(w.phi == shortestRoute(in), where + ": Phi is the shortest route from C_I to C_G");
        zeno::Time hub = std::numeric_limits<zeno::Time>::max();
        for(int i = 0; i < n; ++i)
            hub = std::min(hub, in.d[at(i)] + in.dbar[at(i)]);
        check(w.hubPhi == hub && w.phi <= w.hubPhi, where + ": one-city Phi = min_i (d_i + dbar_i) >= Phi");
        if(zeno::checkFlights(in).hubTriangles)
            check(w.phi == w.hubPhi && w.bound == w.hubBound, where + ": under (T) the shortest route crosses one city");
        shortcuts += w.phi < w.hubPhi;
        check(w.bound == zeno::workBoundOf(w.phi, t, p) && w.hubBound == zeno::workBoundOf(w.hubPhi, t, p), where + ": W from Phi");
        for(int i = 0; i < n; ++i)
        {
            const zeno::Time v = w.potential[at(i)];
            check(0 <= v && v <= in.d[at(i)] && w.phi <= v + in.dbar[at(i)] && v <= w.phi + in.dbar[at(i)], where + ": the potential at a city");
            for(int j = 0; j < n; ++j)
                if(i != j)
                    check(v <= w.potential[at(j)] + in.centralFlight(i, j), where + ": the potential along a central flight");
        }
        zeno::SolveOptions options;
        options.refineSeconds = 2;
        const zeno::BracketResult bracket = zeno::solveBracket(in, options);
        check(bracket.work.bound == w.bound && bracket.work.phi == w.phi, where + ": the bracket carries the work bound");
        check(w.bound <= bracket.upper.front().makespan, where + ": W does not exceed the makespan of a plan");
        check(bracket.fastestRelaxed <= bracket.fastestLower, where + ": lemma R's bound is at most the bracket's");
    }
    check(shortcuts > 0, "some random table has a shortcut");
}

// A crossed instance whose fastest point only W certifies: its certificate
// has `fastest work` and lists T, and the reference checker's branch for it.
void testCertificates()
{
    zeno::SolveOptions options;
    options.plans = true;
    const std::string token = zeno::kHubTriangles;
    check(token == "T", "the token is T");

    // d = (1, 4, 5), dbar = (9, 4, 5): city 1 is crossed with the other two.
    // The table satisfies the triangle inequality, hence (T), and violates
    // (A1-NS). min_i (d_i + dbar_i) = 8, so W = ceil(4 * 8 / 2) = 16, the
    // makespan of the fastest plan; lemma R gives 4.
    zeno::Instance in = instance({1, 4, 5}, {9, 4, 5}, {9, 6, 5}, 3, 2);
    in.central = zeno::FlightTable{{0, 5, 5}, {5, 0, 6}, {5, 6, 0}};
    const zeno::FlightAssumptions flights = zeno::checkFlights(in);
    check(flights.hubTriangles && !flights.a1ns && !flights.alignment.aligned, "the instance: (T), not (A1-NS), crossed");
    const auto bracket = zeno::solveBracket(in, options);
    check(bracket.work.bound == 16 && bracket.fastestByWork(), "W = 16 reaches the fastest plan");
    check(bracket.fastestRelaxed == 4, "lemma R gives 4");
    check(bracket.exact(), "the bracket is exact by W and lemma R");
    const zeno::Certificate cert = roundTrip(zeno::makeBracketCertificate(in, bracket));
    check(cert.fastest == zeno::GapBound::Work && cert.assumptions == std::vector<std::string>{token}, "the certificate: fastest work, assume T");
    check(std::ranges::all_of(cert.gaps, [](zeno::GapBound g) { return g == zeno::GapBound::Relaxed; }), "the gaps are relaxed");
    std::stringstream text;
    zeno::writeCertificate(text, cert);
    check(text.str().find("\nassume T\n") != std::string::npos && text.str().find("\nfastest work\n") != std::string::npos, "written as 'assume T' and 'fastest work'");
    auto report = zeno::checkCertificate(cert);
    check(report.ok && report.relied == std::vector<std::string>{token}, "accepted, relying on T" + firstError(report));

    // Without T or T+AL: rejected.
    zeno::Certificate bad = cert;
    bad.assumptions.clear();
    report = zeno::checkCertificate(bad);
    check(!report.ok && mentions(report.errors, "fastest point: the work bound needs assumption T or T+AL"), "work without T or T+AL is rejected");
    bad.assumptions = {"A1-NS"};
    check(!zeno::checkCertificate(bad).ok, "A1-NS does not stand for T");
    // T+AL states (T), but these durations are crossed.
    bad.assumptions = {zeno::kAlignedRoute};
    report = zeno::checkCertificate(bad);
    check(!report.ok && mentions(report.errors, "listed for crossed durations"), "T+AL on crossed durations is rejected");

    // The fastest point below W (its plan no longer matches it either).
    bad = cert;
    bad.front.front().makespan = 15;
    report = zeno::checkCertificate(bad);
    check(!report.ok && mentions(report.errors, "fastest point: the work bound 16 is not the fastest makespan 15"), "a fastest point below W is rejected");

    // W below the fastest point: Example 5.10 with its default table, whose
    // fastest plan takes 10 and W = 8.
    const zeno::Instance shuttle = instance({1, 3}, {3, 1}, {6, 1}, 3, 2);
    const auto shuttleBracket = zeno::solveBracket(shuttle, options);
    check(shuttleBracket.work.bound == 8 && shuttleBracket.upper.front().makespan == 10 && !shuttleBracket.fastestByWork(), "Example 5.10: W = 8 below the fastest plan found, 10");
    zeno::Certificate shuttleCert = zeno::makeBracketCertificate(shuttle, shuttleBracket);
    check(shuttleCert.fastest != zeno::GapBound::Work && shuttleCert.assumptions == std::vector<std::string>{"A1-NS"}, "Example 5.10, default table: no work bound in its certificate");
    shuttleCert.fastest = zeno::GapBound::Work;
    shuttleCert.assumptions.push_back(token);
    report = zeno::checkCertificate(roundTrip(shuttleCert));
    check(!report.ok && mentions(report.errors, "fastest point: the work bound 8 is not the fastest makespan 10"), "W below the fastest point is rejected");

    // `work` is a kind of the fastest point only.
    std::string gapText = text.str();
    const auto pos = gapText.find("1 relaxed");
    check(pos != std::string::npos, "the certificate has a relaxed gap");
    gapText.replace(pos, 9, "1 work");
    std::stringstream gapStream(gapText);
    bool refused = false;
    try
    {
        (void)zeno::readCertificate(gapStream);
    }
    catch(const std::exception& e)
    {
        refused = std::string(e.what()).find("unknown lower bound 'work'") != std::string::npos;
    }
    check(refused, "a gap of kind work is refused by the reader");

    // (T) violated by a flight that shortens no route: W still certifies the
    // fastest point for this table, but a certificate could not state it.
    zeno::Instance violated = in;
    violated.central = zeno::FlightTable{{0, 4, 5}, {4, 0, 6}, {5, 6, 0}};
    check(!zeno::checkFlights(violated).hubTriangles && zeno::workBound(violated).phi == 8, "the flight of 4 violates (T) and shortens no route");
    const auto violatedBracket = zeno::solveBracket(violated, options);
    check(violatedBracket.fastestByWork(), "W certifies the fastest point for that table");
    bool noCertificate = false;
    try
    {
        (void)zeno::makeBracketCertificate(violated, violatedBracket);
    }
    catch(const std::invalid_argument& e)
    {
        noCertificate = std::string(e.what()).find("violate the hub triangles (T)") != std::string::npos;
    }
    check(noCertificate, "(T) violated: no certificate with the work bound");

    // A shortcut lowers W below every hub plan: the fastest point is not certified.
    zeno::Instance shortcut = instance({1, 9}, {9, 1}, {1, 1}, 3, 2);
    shortcut.central = zeno::FlightTable{{0, 1}, {1, 0}};
    const auto shortcutBracket = zeno::solveBracket(shortcut, options);
    check(shortcutBracket.work.bound == 6 && !shortcutBracket.fastestByWork(), "shortcut: W = 6 certifies nothing");

    // Aligned durations and T+AL: `work` is accepted under T+AL, which states (T).
    // d = (1, 3), dbar = (2, 5), t = p = 2: W = Phi = 3, each plane carries one
    // passenger through city 1. Its one gap is closed by the roles bound.
    const zeno::Instance aligned = instance({1, 3}, {2, 5}, {6, 1}, 2, 2);
    const auto alignedBracket = zeno::solveBracket(aligned, options);
    check(alignedBracket.fastestByWork() && alignedBracket.upper.front().makespan == 3, "aligned, p = t: W = 3 is the fastest makespan");
    zeno::Certificate alignedCert = zeno::makeBracketCertificate(aligned, alignedBracket);
    check(alignedCert.fastest != zeno::GapBound::Work, "the bracket's own bound reaches it: its kind is kept");
    alignedCert.fastest = zeno::GapBound::Work;
    alignedCert.assumptions = {zeno::kAlignedRoute};
    report = zeno::checkCertificate(roundTrip(alignedCert));
    check(report.ok && report.relied == std::vector<std::string>{zeno::kAlignedRoute}, "work and a roles gap under T+AL: accepted, relying on T+AL" + firstError(report));
    alignedCert.assumptions = {"A1-NS", token};
    report = zeno::checkCertificate(roundTrip(alignedCert));
    check(report.ok && report.relied == std::vector<std::string>{"A1-NS", token}, "work and a roles gap under A1-NS and T: accepted, relying on both" + firstError(report));
    alignedCert.assumptions = {"A1-NS"};
    report = zeno::checkCertificate(roundTrip(alignedCert));
    check(!report.ok && mentions(report.errors, "the work bound needs assumption T or T+AL"), "work under A1-NS alone is rejected");
}
} // namespace

int main(int argc, char** argv)
{
    // ut-work [trials]: the number of random instances.
    const int trials = argc > 1 ? std::atoi(argv[1]) : 300;
    std::mt19937 rng(20261130);
    testWorkBoundOf();
    testFixedInstances();
    testRandom(rng, trials);
    testCertificates();
    if(failures == 0)
        std::cout << "ut-work: all checks passed\n";
    else
        std::cerr << failures << " checks failed\n";
    return failures == 0 ? 0 : 1;
}
