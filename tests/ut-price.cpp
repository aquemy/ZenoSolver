// Unit tests of the price bound (Proposition 3.8 of doc/theory/exact-front.md):
// the network of the least central table that (T) allows (zeno::triLowerFlights),
// the checkers' dynamic programs and verification (zeno::evaluatePrice), the
// solver's price search (zeno::searchPrices), its use in the non-symmetric
// bracket, and the certificate kind `price` in the reference checker.
#include <zeno/certificate.hpp>
#include <zeno/flights.hpp>
#include <zeno/ns.hpp>

#include <algorithm>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <optional>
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

std::size_t at(std::int64_t v) { return static_cast<std::size_t>(v); }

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

/// Example 5.10: d = (1, 3), dbar = (3, 1), c = (6, 1), t = 3, p = 2, a central flight of 2.
zeno::Instance example510()
{
    zeno::Instance in = instance({1, 3}, {3, 1}, {6, 1}, 3, 2);
    in.central = zeno::FlightTable{{0, 2}, {2, 0}};
    return in;
}

/// The prices of Shuttle.prices9 (Counterexamples.lean): every plan of makespan at most 9 costs
/// at least 15 under (T).
zeno::PriceProof prices9()
{
    return {9, 1, {{0, 1, 6}, {0, 2, 12}, {1, 2, 7}, {1, 3, 7}, {2, 3, 1}}};
}

constexpr std::int64_t kNone = std::numeric_limits<std::int64_t>::max();

/// An independent computation of min walk and min route, by relaxing the time-expanded network
/// until nothing changes (no layer structure, no round limit), for prices without a cycle of
/// duration 0 and negative weight.
std::pair<std::int64_t, std::int64_t> naive(const zeno::Instance& in, const zeno::PriceProof& proof, bool costs)
{
    const int n = in.n(), L = n + 2, goal = n + 1;
    const auto flights = zeno::triLowerFlights(in);
    const auto price = [&](int a, int b) {
        for(const auto& f : proof.prices)
            if(f.from == a && f.to == b)
                return f.price;
        return std::int64_t{0};
    };
    const auto land = [&](int b) { return b >= 1 && b <= n ? in.c[at(b - 1)] : 0; };
    std::vector<std::int64_t> V(at(proof.level + 1) * at(L), kNone);
    V[0] = 0;
    for(bool changed = true; changed;)
    {
        changed = false;
        for(zeno::Time tau = 0; tau <= proof.level; ++tau)
            for(int x = 0; x < L; ++x)
            {
                const std::int64_t v = V[at(tau) * at(L) + at(x)];
                if(v == kNone)
                    continue;
                const auto improve = [&](zeno::Time t2, int y, std::int64_t c) {
                    auto& cell = V[at(t2) * at(L) + at(y)];
                    if(c < cell)
                    {
                        cell = c;
                        changed = true;
                    }
                };
                if(tau < proof.level)
                    improve(tau + 1, x, v);
                for(const auto& f : flights)
                    if(f.from == x && tau + f.duration <= proof.level)
                        improve(tau + f.duration, f.to, v + (costs ? proof.q * land(f.to) : 0) - price(f.from, f.to));
            }
    }
    std::vector<std::int64_t> rho(at(L), kNone);
    rho[0] = 0;
    for(bool changed = true; changed;)
    {
        changed = false;
        for(const auto& f : flights)
            if(rho[at(f.from)] != kNone && rho[at(f.from)] + price(f.from, f.to) < rho[at(f.to)])
            {
                rho[at(f.to)] = rho[at(f.from)] + price(f.from, f.to);
                changed = true;
            }
    }
    return {V[at(proof.level) * at(L) + at(goal)], rho[at(goal)]};
}

/// A table that satisfies (T): the least one plus 0..2 (at least 1), as in E14.
zeno::FlightTable tableT(std::mt19937& rng, const std::vector<zeno::Time>& d, const std::vector<zeno::Time>& db)
{
    const std::size_t n = d.size();
    zeno::FlightTable D(n, std::vector<zeno::Time>(n, 0));
    for(std::size_t i = 0; i < n; ++i)
        for(std::size_t j = i + 1; j < n; ++j)
        {
            const zeno::Time low = std::max(std::max(d[i], d[j]) - std::min(d[i], d[j]), std::max(db[i], db[j]) - std::min(db[i], db[j]));
            D[i][j] = D[j][i] = std::max<zeno::Time>(1, low) + static_cast<zeno::Time>(rng() % 3);
        }
    return D;
}

void testNetwork()
{
    const zeno::Instance in = example510();
    const auto flights = zeno::triLowerFlights(in);
    check(flights.size() == 12, "Example 5.10 has n^2 + 4n = 12 flights on triLower");
    const auto duration = [&](int a, int b) -> zeno::Time {
        for(const auto& f : flights)
            if(f.from == a && f.to == b)
                return f.duration;
        return -1;
    };
    check(duration(0, 1) == 1 && duration(1, 0) == 1 && duration(0, 2) == 3 && duration(3, 1) == 3 && duration(2, 3) == 1,
          "hub flights last d and dbar");
    check(duration(1, 2) == 2 && duration(2, 1) == 2, "the central flight of triLower lasts max(|1 - 3|, |3 - 1|) = 2");
    check(duration(1, 1) == 0 && duration(2, 2) == 0, "self-loops last 0");
    check(duration(0, 3) == -1 && duration(3, 0) == -1 && duration(0, 0) == -1 && duration(3, 3) == -1, "no flight between hubs");
}

void testExample510()
{
    const zeno::Instance in = example510();
    const zeno::PriceEvaluation e = zeno::evaluatePrice(in, prices9(), true);
    check(e.verified, "the prices of Shuttle.prices9 verify: " + e.error);
    check(e.reachable && e.walk == -12 && e.route == 13 && e.value == 15 && e.bound == 15,
          "V(9, C_G) = -12, rho(C_G) = 13, bound 15, got " + std::to_string(e.walk) + ", " + std::to_string(e.route) + ", " + std::to_string(e.bound));
    // The same prices with q = 2 halve the price part: the bound drops.
    zeno::PriceProof half = prices9();
    half.q = 2;
    const zeno::PriceEvaluation h = zeno::evaluatePrice(in, half, true);
    check(h.verified && h.bound < 15, "doubling q without the prices weakens the bound");
    // Lemma 3.5 gives 4 at this level; the search finds 15 too.
    const zeno::PriceSearch s = zeno::searchPrices(in, 9, zeno::Cost{15});
    check(s.proof.has_value(), "the search certifies cost >= 15 at level 9 on Example 5.10");
    if(s.proof)
    {
        const zeno::PriceEvaluation f = zeno::evaluatePrice(in, *s.proof, true);
        check(f.verified && f.bound >= 15, "the search's proof evaluates to at least 15");
    }
    check(!zeno::searchPrices(in, 9, zeno::Cost{16}).proof, "no prices reach 16 at level 9 (a plan of cost 15 and makespan 8 exists)");
    // The fastest makespan under (T) is 8 (a plan through the central flight): level 7 is infeasible.
    const zeno::PriceSearch fast = zeno::searchPrices(in, 7, std::nullopt);
    check(fast.proof.has_value(), "the search proves that no plan has makespan at most 7");
    if(fast.proof)
        check(zeno::evaluatePrice(in, *fast.proof, false).infeasible, "the infeasibility proof evaluates");
    check(!zeno::searchPrices(in, 8, std::nullopt).proof, "no infeasibility proof at level 8");
}

void testRejections()
{
    const zeno::Instance in = example510();
    // A price above q c on a self-loop: a cycle of duration 0 with negative weight, so the walk
    // bound fails along it.
    zeno::PriceProof loop = prices9();
    loop.prices.push_back({1, 1, 7});
    const zeno::PriceEvaluation e = zeno::evaluatePrice(in, loop, true);
    check(!e.verified && e.error.find("fails along the flight 1 -> 1") != std::string::npos, "a negative self-loop fails verification: " + e.error);
    zeno::PriceProof equal = prices9();
    equal.prices.push_back({1, 1, 6});
    check(zeno::evaluatePrice(in, equal, true).verified, "a self-loop priced at exactly q c verifies");
    // Malformed prices.
    zeno::PriceProof bad = prices9();
    bad.prices.push_back({0, 3, 1});
    check(!zeno::evaluatePrice(in, bad, true).verified, "a price between the hubs is rejected");
    bad = prices9();
    bad.prices.push_back({0, 1, 2});
    check(!zeno::evaluatePrice(in, bad, true).verified, "two prices on one flight are rejected");
    bad = prices9();
    bad.prices.push_back({4, 1, 2});
    check(!zeno::evaluatePrice(in, bad, true).verified, "a location outside 0..n+1 is rejected");
    bad = prices9();
    bad.q = 0;
    check(!zeno::evaluatePrice(in, bad, true).verified, "q = 0 is rejected");
    // Overflow is caught, not undefined.
    bad = prices9();
    bad.q = std::int64_t{1} << 40;
    zeno::Instance big = in;
    big.c = {std::int64_t{1} << 36, 1};
    check(!zeno::evaluatePrice(big, bad, true).verified, "an overflowing q c is rejected");
}

void testRandom()
{
    std::mt19937 rng(2026);
    int instances = 0, compared = 0, certified = 0, infeasible = 0;
    for(int trial = 0; trial < 120; ++trial)
    {
        const int n = 2 + static_cast<int>(rng() % 3);
        std::vector<zeno::Time> d(at(n)), db(at(n));
        std::vector<zeno::Cost> c(at(n));
        for(int i = 0; i < n; ++i)
        {
            d[at(i)] = 1 + static_cast<zeno::Time>(rng() % 6);
            db[at(i)] = 1 + static_cast<zeno::Time>(rng() % 6);
            c[at(i)] = static_cast<zeno::Cost>(rng() % 8);
        }
        if(d == db)
            continue;
        const int p = 1 + static_cast<int>(rng() % 2);
        const int t = p + static_cast<int>(rng() % 2);
        zeno::Instance in = instance(d, db, c, t, p);
        in.central = tableT(rng, d, db);
        ++instances;
        // Random prices on the flights of positive duration: the DP equals the naive relaxation.
        for(int k = 0; k < 3; ++k)
        {
            zeno::PriceProof proof;
            proof.level = 2 + static_cast<zeno::Time>(rng() % 20);
            proof.q = 1 + static_cast<std::int64_t>(rng() % 3);
            for(const auto& f : zeno::triLowerFlights(in))
                if(f.duration > 0 && rng() % 2)
                    proof.prices.push_back({f.from, f.to, static_cast<std::int64_t>(rng() % 9)});
            for(bool costs : {true, false})
            {
                const zeno::PriceEvaluation e = zeno::evaluatePrice(in, proof, costs);
                const auto [walk, route] = naive(in, proof, costs);
                check(e.verified, "random prices on flights of positive duration verify: " + e.error);
                check(e.reachable == (walk != kNone) && (!e.reachable || e.walk == walk) && e.route == route,
                      "the DP agrees with the naive relaxation");
                ++compared;
            }
        }
        // The bound never exceeds the cost of a plan the bracket achieves within the level, and
        // infeasibility is never claimed at the makespan of an achieved plan.
        zeno::SolveOptions options;
        options.threads = 1;
        options.switches.priceBound = false;
        const zeno::BracketResult bracket = zeno::solveBracket(in, options);
        for(std::size_t i = 0; i + 1 < bracket.upper.size(); ++i)
        {
            const zeno::Time level = bracket.upper[i + 1].makespan - 1;
            const zeno::PriceSearch s = zeno::searchPrices(in, level, bracket.upper[i].cost);
            if(!s.proof)
                continue;
            ++certified;
            const zeno::PriceEvaluation e = zeno::evaluatePrice(in, *s.proof, true);
            check(e.verified && e.bound >= bracket.upper[i].cost, "a found proof reaches its target");
            for(const auto& point : bracket.upper)
                if(point.makespan <= level)
                    check(e.bound <= point.cost, "the price bound never exceeds an achieved cost within its level");
        }
        const zeno::Time first = bracket.upper.front().makespan;
        if(const zeno::PriceSearch s = zeno::searchPrices(in, first - 1, std::nullopt); s.proof)
            ++infeasible;
        for(zeno::Time level : {first, first + 3})
            if(const zeno::PriceSearch s = zeno::searchPrices(in, level, std::nullopt); s.proof)
                check(false, "infeasibility claimed at or above the makespan of an achieved plan");
    }
    check(instances > 80 && compared > 400, "enough random instances");
    check(certified > 20, "the search certifies some gaps: " + std::to_string(certified));
    check(infeasible > 20, "the search certifies some fastest points: " + std::to_string(infeasible));
    std::cout << "random: " << instances << " instances, " << compared << " DP comparisons, " << certified << " gaps and " << infeasible
              << " fastest points certified\n";
}

/// The crossed instance of tests/aligned/price-crossed.dat.
zeno::Instance priceCrossed()
{
    zeno::Instance in = instance({2, 1, 4}, {8, 6, 6}, {1, 6, 6}, 3, 2);
    in.central = zeno::FlightTable{{0, 2, 2}, {2, 0, 3}, {2, 3, 0}};
    return in;
}

zeno::Certificate roundTrip(const zeno::Certificate& cert)
{
    std::stringstream text;
    zeno::writeCertificate(text, cert);
    return zeno::readCertificate(text);
}

bool mentions(const zeno::CertificateCheck& report, const std::string& text)
{
    return std::ranges::any_of(report.errors, [&](const std::string& e) { return e.find(text) != std::string::npos; });
}

void testBracket()
{
    const zeno::Instance in = priceCrossed();
    zeno::SolveOptions options;
    options.plans = true;
    options.threads = 1;
    const zeno::BracketResult on = zeno::solveBracket(in, options);
    options.switches.priceBound = false;
    const zeno::BracketResult off = zeno::solveBracket(in, options);
    check(on.upper == off.upper, "the price bound does not change the points");
    // BracketResult::exact() does not read the central flights (the bounds of `off` close every gap
    // under (A1-NS)); main.cpp counts only the bounds that hold for them (test price/off).
    check(on.exact() && std::ranges::none_of(off.gapPrice, [](const auto& g) { return g.has_value(); }), "only `on` has prices");
    check(on.fastestPrice.has_value() && !off.fastestPrice.has_value(), "the fastest point is certified by prices");
    check(on.gapPrice.size() == 3 && std::ranges::all_of(on.gapPrice, [](const auto& g) { return g.has_value(); }), "every gap is certified by prices");
    check(on.price.searched && on.price.gapsTried == 3 && on.price.gapsCertified == 3 && on.price.fastestCertified, "the price statistics");
    check(!off.price.searched, "nothing is searched with the switch off");
    for(std::size_t i = 0; i < on.gapPrice.size(); ++i)
        if(on.gapPrice[i])
            check(zeno::evaluatePrice(in, *on.gapPrice[i], true).bound >= on.upper[i].cost, "each gap's prices reach its cost");

    // A table that violates (T): no price search.
    zeno::Instance shortFlight = in;
    shortFlight.central = zeno::FlightTable{{0, 1, 2}, {1, 0, 3}, {2, 3, 0}}; // |8 - 6| = 2 > 1
    options.switches.priceBound = true;
    check(!zeno::solveBracket(shortFlight, options).price.searched, "no price search when the central flights violate (T)");

    // The certificate: every bound is `price`, under T, and the reference checker accepts it.
    const zeno::Certificate cert = zeno::makeBracketCertificate(in, on);
    check(cert.assumptions == std::vector<std::string>{"T"}, "the certificate lists T alone");
    check(cert.fastest == zeno::GapBound::Price && std::ranges::all_of(cert.gaps, [](zeno::GapBound g) { return g == zeno::GapBound::Price; }),
          "the certificate's kinds are price");
    const zeno::Certificate read = roundTrip(cert);
    check(read.fastestPrice == cert.fastestPrice && read.gapPrices == cert.gapPrices, "prices survive writing and reading");
    const zeno::CertificateCheck accepted = zeno::checkCertificate(read);
    check(accepted.ok && accepted.relied == std::vector<std::string>{"T"} && accepted.reliedPrice && !accepted.reliedWork,
          "the reference checker accepts it, relying on T for the price bound");

    // Rejections: no token, the wrong token, a wrong level, a negative self-loop, a bound below the cost,
    // an infeasibility proof that proves nothing.
    zeno::Certificate bad = read;
    bad.assumptions = {};
    check(mentions(zeno::checkCertificate(bad), "needs assumption T or T+AL"), "price without T or T+AL is rejected");
    bad.assumptions = {"A1-NS"};
    check(mentions(zeno::checkCertificate(bad), "needs assumption T or T+AL"), "price under A1-NS alone is rejected");
    bad = read;
    bad.gapPrices[0].level -= 1;
    check(mentions(zeno::checkCertificate(bad), "is at level"), "a price gap at the wrong level is rejected");
    bad = read;
    bad.gapPrices[2].prices.push_back({1, 1, 2 * bad.gapPrices[2].q});
    check(mentions(zeno::checkCertificate(bad), "fails along the flight 1 -> 1"), "a price that breaks an inequality is rejected");
    bad = read;
    for(auto& f : bad.gapPrices[2].prices)
        if(f.from == 1 && f.to == 4)
            f.price = 0;
    check(mentions(zeno::checkCertificate(bad), "is below the cost"), "a price bound below the cost is rejected");
    bad = read;
    bad.fastestPrice.prices.clear();
    check(mentions(zeno::checkCertificate(bad), "does not rule out faster plans"), "an empty infeasibility proof is rejected");
    bad = read;
    bad.assumptions = {"T+AL"};
    check(!zeno::checkCertificate(bad).ok, "T+AL is rejected for crossed durations");
}

/// The verdicts of the reference checker on the Lean test certificates that use `price`: the
/// accepted ones must be accepted, the rejected ones rejected (by the reader or the checker).
void testLeanCertificates()
{
    int seen = 0;
    for(const char* dir : {"accepted", "rejected"})
        for(const auto& entry : std::filesystem::directory_iterator(std::filesystem::path(ZS_LEAN_CERTIFICATES) / dir))
        {
            const std::string name = entry.path().filename().string();
            if(!name.starts_with("v2-price-"))
                continue;
            ++seen;
            std::ifstream file(entry.path());
            bool ok = false;
            try
            {
                ok = zeno::checkCertificate(zeno::readCertificate(file)).ok;
            }
            catch(const std::runtime_error&)
            {
                ok = false;
            }
            check(ok == (std::string(dir) == "accepted"), std::string(dir) + "/" + name + ": the reference checker disagrees");
        }
    check(seen >= 10, "the Lean test certificates with price are found: " + std::to_string(seen));
}

void testSizeCap()
{
    const zeno::Instance in = example510();
    zeno::PriceSearchOptions tight;
    tight.verifyWork = 50;
    check(zeno::searchPrices(in, 9, zeno::Cost{15}, tight).skipped, "a level beyond the verification cap is skipped");
    zeno::PriceSearchOptions little;
    little.work = 100;
    check(zeno::searchPrices(in, 9, zeno::Cost{15}, little).skipped, "a level beyond the work budget is skipped");
}
} // namespace

int main()
{
    try
    {
        testNetwork();
        testExample510();
        testRejections();
        testRandom();
        testBracket();
        testLeanCertificates();
        testSizeCap();
    }
    catch(const std::exception& e)
    {
        std::cerr << "exception: " << e.what() << "\n";
        return 1;
    }
    if(failures)
    {
        std::cerr << failures << " failure(s)\n";
        return EXIT_FAILURE;
    }
    std::cout << "ut-price: all tests passed\n";
    return 0;
}
