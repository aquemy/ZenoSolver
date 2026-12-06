// Instances on a flight graph and their certificates, format v3 (zeno/graph.hpp): the readers
// and writers, the simulation on a graph, the bounds of the trees, the verdicts of the reference
// checker on the Lean test certificates of the format, which the Lean checker (GraphCert.check,
// lean/test/run.sh) gives too, and the solver (zeno/graph_solve.hpp) on the instances of the
// examples, whose fronts their certificates state.
#include <zeno/graph.hpp>
#include <zeno/graph_solve.hpp>

#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>

namespace
{
int failures = 0;

void check(bool ok, const std::string& what)
{
    if(!ok)
    {
        ++failures;
        std::cerr << "FAIL: " << what << "\n";
    }
}

/// Example 8.18 of the theory note, `GraphCerts.HubFlight` in Lean: one city, a flight between
/// the hubs in both directions, three passengers and two planes.
constexpr const char* kHubFlight = R"(zeno-graph 1
# one city and a flight between the hubs
graph 1 3 2
c 2
flights 6
0 1 1
0 2 3
1 0 1
1 2 1
2 0 3
2 1 1
end
)";

zeno::GraphInstance parseInstance(const std::string& text)
{
    std::istringstream in(text);
    return zeno::readGraphInstance(in);
}

bool instanceRejected(const std::string& text, const std::string& mention)
{
    try
    {
        (void)parseInstance(text);
    }
    catch(const std::runtime_error& e)
    {
        return std::string(e.what()).find(mention) != std::string::npos;
    }
    return false;
}

void testInstanceFormat()
{
    const zeno::GraphInstance g = parseInstance(kHubFlight);
    check(g.n == 1 && g.t == 3 && g.p == 2 && g.c.size() == 1 && g.flights.size() == 6, "the instance is read");
    check(g.flights[1] == zeno::GraphFlight{0, 2, 3}, "a flight between the hubs is read");
    std::ostringstream out;
    zeno::writeGraphInstance(out, g);
    const zeno::GraphInstance back = parseInstance(out.str());
    check(back.flights == g.flights && back.c == g.c && back.t == g.t && back.p == g.p, "the instance reads back as written");
    std::string twice = kHubFlight;
    twice.replace(twice.find("flights 6\n0 1 1"), 15, "flights 7\n0 1 1\n0 1 2");
    check(instanceRejected(twice, "listed twice"), "an ordered pair listed twice is rejected");
    std::string outside = kHubFlight;
    outside.replace(outside.find("2 1 1"), 5, "2 3 1");
    check(instanceRejected(outside, "outside 0..2"), "a location outside 0..n+1 is rejected");
    std::string noPlane = kHubFlight;
    noPlane.replace(noPlane.find("graph 1 3 2"), 11, "graph 1 3 0");
    check(instanceRejected(noPlane, "p >= 1"), "an instance without a plane is rejected");
    check(instanceRejected(std::string(kHubFlight) + "0 1 1\n", "content after 'end'"), "nothing may follow end");
    std::string version = kHubFlight;
    version.replace(0, 12, "zeno-graph 2");
    check(instanceRejected(version, "unsupported version 2"), "an unknown version is rejected");
}

void testSimulation()
{
    const zeno::GraphInstance g = parseInstance(kHubFlight);
    using zeno::Leg;
    // Plane 1 carries passenger 1 to C_G directly; plane 2 carries passengers 2 and 3 through the
    // city. Locations: 0 = C_I, 1 = the city, 2 = C_G.
    zeno::Plan plan;
    plan.planes = {{Leg{0, 2, 0, 3, 0}}, {Leg{0, 1, 0, 1, 1}, Leg{1, 0, 1, 2, -1}, Leg{0, 1, 2, 3, 2}, Leg{1, 2, 3, 4, 2}}};
    zeno::PlanCheck sim = zeno::checkGraphPlan(g, plan);
    check(!sim.ok && sim.error.find("passenger 2") != std::string::npos, "a passenger left in the city is reported: " + sim.error);
    plan.planes[1] = {Leg{0, 1, 0, 1, 1}, Leg{1, 2, 1, 2, 1}, Leg{2, 0, 2, 5, -1}, Leg{0, 2, 5, 8, 2}};
    sim = zeno::checkGraphPlan(g, plan);
    check(sim.ok && sim.cost == 2 && sim.makespan == 8, "a plan with flights between the hubs is feasible: " + sim.error);
    plan.planes[0] = {Leg{0, 2, 0, 4, 0}};
    sim = zeno::checkGraphPlan(g, plan);
    check(!sim.ok && sim.error.find("lasts 3") != std::string::npos, "a leg of the wrong duration is rejected: " + sim.error);
    plan.planes[0] = {Leg{0, 0, 0, 0, -1}, Leg{0, 2, 0, 3, 0}};
    sim = zeno::checkGraphPlan(g, plan);
    check(!sim.ok && sim.error.find("not a flight") != std::string::npos, "a self-leg that is not listed is rejected: " + sim.error);
    zeno::GraphInstance loop = g;
    loop.flights.push_back({0, 0, 0});
    sim = zeno::checkGraphPlan(loop, plan);
    check(sim.ok, "a listed self-leg is a flight: " + sim.error);
}

void testBounds()
{
    const zeno::GraphInstance g = parseInstance(kHubFlight);
    // Without prices, the floor is the cheapest cost of a walk to C_G without time: 0 (the flight between the hubs).
    zeno::SplitTree leaf;
    const zeno::GraphTreeBound floor = zeno::graphTreeBound(g, std::nullopt, leaf, true);
    check(floor.bound == 0 && floor.leaves == 1 && floor.failed == 0, "the floor of a leaf without prices is 0");
    // A leaf of denominator 0 gives no bound, and says why.
    leaf.q = 0;
    const zeno::GraphTreeBound none = zeno::graphTreeBound(g, 5, leaf, true);
    check(none.bound == 0 && none.failed == 1 && none.firstFailure.find("denominator") != std::string::npos, "a leaf of denominator 0 gives no bound");
    // No plane reaches C_G by time 0: the walk bound is infinite.
    leaf.q = 1;
    check(zeno::isInf(zeno::graphTreeBound(g, 0, leaf, true).bound), "no walk reaches C_G at time 0");
    // A positive charge on a city without an upper end gives no bound; a branch gives it one.
    leaf.charges = {{0, 1}};
    check(zeno::graphTreeBound(g, 5, leaf, true).failed == 1, "a positive charge needs an upper end");
    zeno::SplitTree branch;
    branch.leaf = false;
    branch.city = 0;
    branch.k = 2;
    branch.children = {leaf, zeno::SplitTree{}};
    const zeno::GraphTreeBound split = zeno::graphTreeBound(g, 5, branch, true);
    check(split.leaves == 2 && split.failed == 0, "the low case of a branch has an upper end");
}

/// The verdicts on the test certificates of format v3: accepted/ must be accepted and rejected/
/// rejected, by the reader or the checker; the Lean checker gives the same verdicts
/// (lean/test/run.sh). Every accepted certificate writes and reads back the same.
void testLeanCertificates()
{
    int seen = 0;
    for(const char* dir : {"accepted", "rejected"})
        for(const auto& entry : std::filesystem::directory_iterator(std::filesystem::path(ZS_LEAN_CERTIFICATES) / dir))
        {
            const std::string name = entry.path().filename().string();
            if(!name.starts_with("v3-"))
                continue;
            ++seen;
            std::ifstream file(entry.path());
            const std::string text{std::istreambuf_iterator<char>(file), std::istreambuf_iterator<char>()};
            check(zeno::certificateVersion(text).value_or("") == "3" || std::string(dir) == "rejected", name + ": version 3");
            bool ok = false;
            try
            {
                std::istringstream in(text);
                const zeno::GraphCertificate cert = zeno::readGraphCertificate(in);
                ok = zeno::checkGraphCertificate(cert).ok;
                if(ok)
                {
                    std::ostringstream out;
                    zeno::writeGraphCertificate(out, cert);
                    std::istringstream again(out.str());
                    std::ostringstream twice;
                    zeno::writeGraphCertificate(twice, zeno::readGraphCertificate(again));
                    check(out.str() == twice.str(), name + ": writes and reads back the same");
                }
            }
            catch(const std::runtime_error&)
            {
                ok = false;
            }
            check(ok == (std::string(dir) == "accepted"), std::string(dir) + "/" + name + ": the reference checker disagrees");
        }
    check(seen >= 140, "the Lean test certificates of format v3 are found: " + std::to_string(seen));
}
/// The solver on the instances of the five examples (Examples 8.18 and 8.21 of the theory note):
/// the front of each certificate, exact, with a certificate that the checker accepts.
void testSolve()
{
    for(const char* name : {"path", "oneway", "hubflight", "split", "flightsplit"})
    {
        std::ifstream file(std::filesystem::path(ZS_LEAN_CERTIFICATES) / "accepted" / ("v3-graph-" + std::string(name) + ".cert"));
        const zeno::GraphCertificate given = zeno::readGraphCertificate(file);
        const zeno::GraphSolveResult r = zeno::solveGraph(given.instance);
        check(r.front == given.front, std::string(name) + ": the solver finds the front of the certificate");
        check(r.exact && r.certificate && zeno::checkGraphCertificate(*r.certificate).ok, std::string(name) + ": the front is exact, with an accepted certificate");
        check(r.rejected == 0, std::string(name) + ": no plan is rejected by the simulation");
        for(std::size_t i = 0; i < r.plans.size(); ++i)
        {
            const zeno::PlanCheck sim = zeno::checkGraphPlan(given.instance, r.plans[i]);
            check(sim.ok && sim.cost == r.front[i].cost && sim.makespan == r.front[i].makespan, std::string(name) + ": every plan has its point");
        }
    }
    // Without the thread configurations and without the closure, nothing is found, and nothing is claimed.
    std::ifstream file(std::filesystem::path(ZS_LEAN_CERTIFICATES) / "accepted" / "v3-graph-path.cert");
    zeno::GraphSolveOptions none;
    none.threads = false;
    none.closure = false;
    const zeno::GraphSolveResult r = zeno::solveGraph(zeno::readGraphCertificate(file).instance, none);
    check(r.front.empty() && !r.exact, "no source of plans: an empty front, not exact");
    // A graph with no route back from C_G and t > p has no plan.
    zeno::GraphInstance g = parseInstance(kHubFlight);
    std::erase_if(g.flights, [](const zeno::GraphFlight& f) { return f.from == 2; });
    const zeno::GraphSolveResult none2 = zeno::solveGraph(g);
    check(none2.front.empty() && !none2.exact, "no way back from C_G: no plan");
}
} // namespace

int main()
{
    testInstanceFormat();
    testSimulation();
    testBounds();
    testLeanCertificates();
    testSolve();
    if(failures > 0)
    {
        std::cerr << failures << " failure(s)\n";
        return EXIT_FAILURE;
    }
    std::cout << "ut-graph: all tests passed\n";
    return EXIT_SUCCESS;
}
