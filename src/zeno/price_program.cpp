// The linear program of the prices of Proposition 3.8 (solvePriceProgram and
// PricePrograms, zeno/flights.hpp), solved by column generation.
//
// Rows: one for the planes, one for the passengers, one per flight a -> b of
// Network.triLower with a != b. Columns:
//   a walk W of a plane, from C_I at time 0 to C_G by the level: 1 in the
//     planes' row, the number of times it flies each flight; its cost is the
//     sum of its landing costs (0 without a target);
//   a route R of a passenger, from C_I to C_G: 1 in the passengers' row, -1
//     per flight; cost 0 (-1 without a target: the passengers carried are
//     maximised);
//   the slack of a flight (planes that fly it without a passenger): -1 in its row;
//   the relief of a flight of duration 0: +1 in its row, at the landing cost
//     of its end (0 without a target). It is the cap q c(b) of evaluatePrice's
//     prices on such flights, which keeps the cycles of duration 0 non-negative;
//   the passengers left behind: 1 in the passengers' row, at a cost above
//     every price of a route (0 without a target).
// minimise the cost, with p in the planes' row, t in the passengers' row and
// 0 in the flights' rows. The dual values of the flights' rows are the prices
// mu, and the value of prices, p minwalk(c - mu) + t minroute(mu), is the
// bound of Proposition 3.8 before rounding: it is computed by the two oracles
// that also price the columns out, whenever the prices are in their box.
//
// The programs of the gaps of one instance have the same rows, and a walk that
// reaches C_G by a level reaches it by any later one: PricePrograms keeps the
// basis from one gap to the next.
#include <zeno/flights.hpp>

#include "price_lp.hpp"

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <limits>
#include <memory>
#include <numeric>
#include <optional>

namespace zeno
{
namespace
{

std::size_t at(std::int64_t v) { return static_cast<std::size_t>(v); }

/// The landing cost of a location: c of a city, 0 at a hub.
std::int64_t landing(const Instance& in, int loc) { return loc >= 1 && loc <= in.n() ? in.c[at(loc - 1)] : 0; }

using namespace detail::lp;
} // namespace

/// The programs of one instance: the rows, the flights and the basis, which
/// the gaps share.
struct PricePrograms::State
{
    State(const Instance& instance, const PriceSearchOptions& searchOptions, const std::vector<CentralEntry>& listedFlightsOf)
        : in(instance), options(searchOptions), listed(listedFlightsOf), all(listedFlights(instance, listed))
    {
        // The unit of time: every duration of the table is a multiple of it.
        for(const PriceFlight& f : all)
            g = std::gcd(g, f.duration);
        if(g == 0)
            g = 1;
    }

    const Instance& in;
    PriceSearchOptions options;
    std::vector<CentralEntry> listed; ///< the central flights of the table (empty: the least table that (T) allows)
    std::vector<PriceFlight> all;
    Time g = 0;
    // The basis kept from the last program with a target, its level and the cost of a passenger left behind.
    std::optional<Basis> basis;
    Time basisLevel = 0;
    double leftBehind = 0;
    int sinceFactor = 0;

    PriceProgram solve(Time level, std::optional<Cost> target, std::uint64_t budget);
};

PriceProgram PricePrograms::State::solve(Time level, std::optional<Cost> target, std::uint64_t budget)
{
    PriceProgram out;
    const bool costs = target.has_value();
    const int L = in.n() + 2;
    if(level < 0)
        return out;
    const std::uint64_t perVerification = (static_cast<std::uint64_t>(level) + 1) * all.size();
    if(perVerification > options.verifyWork)
        return out; // a certificate's check would be too large (searchPrices skips the level too)
    std::vector<Arc> arcList;
    for(const PriceFlight& f : all)
        if(f.from != f.to)
        {
            const double land = costs ? static_cast<double>(landing(in, f.to)) : 0.0;
            arcList.push_back({f.from, f.to, f.duration / g, land, f.duration == 0 ? land : kInf});
        }
    const std::size_t A = arcList.size(), m = A + 2;
    // Rows: 0 the planes, 1 the passengers, 2 + k the flight k.
    constexpr std::size_t kPlanes = 0, kPassengers = 1, kFlights = 2;
    const std::uint64_t perPivot = 2 * static_cast<std::uint64_t>(m) * m, perFactor = static_cast<std::uint64_t>(m) * m * m;
    Oracles oracles(std::move(arcList), L, level / g);
    const std::vector<Arc>& arcs = oracles.arcs();
    // The basis of the gap before is a basis of this program: its walks reach C_G by a lower
    // level, and the rows and the costs are the same. Without a target the costs differ.
    const bool warm = costs && basis && basisLevel <= level;
    // The program must fit a factorisation and a few pivots, or it is not started.
    if((warm ? 0 : perFactor) + 8 * (perPivot + oracles.work()) > budget)
        return out;
    out.ran = true;

    // The verified bound of real prices scaled by a denominator and rounded.
    std::uint64_t verificationWork = 0;
    const auto verify = [&](const std::vector<double>& real, std::int64_t q) -> bool {
        if(verificationWork + perVerification > options.evaluationWork)
            return false;
        verificationWork += perVerification;
        PriceProof proof;
        proof.level = level;
        proof.q = q;
        for(std::size_t k = 0; k < A; ++k)
        {
            double scaled = std::round(static_cast<double>(q) * real[k]);
            if(arcs[k].duration == 0)
                scaled = std::min(scaled, static_cast<double>(q) * arcs[k].land);
            if(scaled >= 1 && scaled < 1e15)
                proof.prices.push_back({arcs[k].from, arcs[k].to, static_cast<std::int64_t>(scaled)});
        }
        const PriceEvaluation e = evaluatePrice(in, proof, costs, listed);
        ++out.evaluations;
        if(e.verified && (costs ? e.bound >= *target : e.infeasible))
        {
            out.proof = std::move(proof);
            return true;
        }
        return false;
    };
    // The prices of a basis are fractions: the least denominator that makes
    // them all integers, then the denominators of the ascent on rounded prices.
    // A proof replaces the one already held only if its denominator is smaller.
    const auto consider = [&](const std::vector<double>& real) {
        const std::int64_t current = out.proof ? out.proof->q : std::numeric_limits<std::int64_t>::max();
        std::int64_t exact = 0;
        for(std::int64_t q = 1; q <= options.maxDenominator && q < current && exact == 0; ++q)
        {
            bool integers = true;
            for(std::size_t k = 0; k < A && integers; ++k)
            {
                const double scaled = static_cast<double>(q) * real[k];
                integers = std::abs(scaled - std::round(scaled)) <= kInteger;
            }
            if(integers)
                exact = q;
        }
        if(exact != 0 && verify(real, exact))
            return;
        for(std::int64_t q : options.denominators)
            if(q != exact && q < current && verify(real, q))
                return;
    };

    std::vector<double> mu(A, 0.0), w(A), y(m), u(m), column(m), lastTried;
    std::vector<int> count(A), use(A);
    const double routeCost = costs ? 0.0 : -1.0;
    // Without a target the program is not kept: its basis lives here.
    std::optional<Basis> own;
    double ownLeftBehind = 0;
    int ownSinceFactor = 0;
    std::optional<Basis>& held = costs ? basis : own;
    double& left = costs ? leftBehind : ownLeftBehind;
    int& since = costs ? sinceFactor : ownSinceFactor;
    if(!warm)
    {
        held.reset();
        for(std::size_t k = 0; k < A; ++k)
            w[k] = arcs[k].land;
        out.work += oracles.work();
        const double V = oracles.walk(w, count);
        if(V == kInf)
        {
            // No walk reaches C_G by the level: no plan does, and any prices prove it.
            verify(mu, 1);
            out.finished = !out.proof;
            return out;
        }
        // The right-hand sides. Those of the flights are 0, perturbed downwards by
        // distinct amounts (a fixed sequence, no random number), so that the basic
        // values are positive and the simplex does not cycle; the duals, which are
        // all that is read, do not depend on them.
        std::vector<double> rhs(m, 0.0);
        rhs[kPlanes] = in.p;
        rhs[kPassengers] = in.t;
        std::uint64_t state = 0x9E3779B97F4A7C15ULL;
        for(std::size_t k = 0; k < A; ++k)
        {
            state = state * 6364136223846793005ULL + 1442695040888963407ULL;
            rhs[kFlights + k] = -1e-6 * (1.0 + static_cast<double>(state >> 11) / 9007199254740992.0);
        }
        // The first basis: the cheapest walk, every passenger left behind, the slack of every flight.
        left = costs ? 2.0 * (static_cast<double>(*target) + 1.0) : 0.0;
        held.emplace(m, std::move(rhs));
        std::ranges::fill(column, 0.0);
        column[kPlanes] = 1.0;
        for(std::size_t k = 0; k < A; ++k)
            column[kFlights + k] = count[k];
        held->set(kPlanes, column, V, Basis::Kind::Walk);
        std::ranges::fill(column, 0.0);
        column[kPassengers] = 1.0;
        held->set(kPassengers, column, left, Basis::Kind::LeftBehind);
        for(std::size_t k = 0; k < A; ++k)
        {
            std::ranges::fill(column, 0.0);
            column[kFlights + k] = -1.0;
            held->set(kFlights + k, column, 0.0, Basis::Kind::Slack);
        }
        out.work += perFactor;
        since = 0;
        if(!held->factor())
        {
            held.reset();
            return out;
        }
    }
    Basis& B = *held;
    if(costs)
        basisLevel = level;
    B.duals(y);

    const double goal = costs ? static_cast<double>(*target) - 1.0 : 0.0; // the real value must exceed it
    int raised = 0;
    // Factorises the basis again; false (and no basis is kept) if it is singular or the budget is out.
    const auto refactor = [&]() -> bool {
        if(out.work + perFactor > budget)
            return false;
        out.work += perFactor;
        since = 0;
        if(!B.factor())
        {
            held.reset();
            return false;
        }
        B.duals(y);
        return true;
    };
    while(true)
    {
        if(out.work + perPivot + oracles.work() > budget)
            return out; // out of budget: no verdict
        // A price outside its box brings the slack or the relief of its flight in.
        double reduced = -kBox;
        Basis::Kind kind = Basis::Kind::Slack;
        std::size_t arc = A;
        for(std::size_t k = 0; k < A; ++k)
        {
            if(y[kFlights + k] < reduced)
            {
                reduced = y[kFlights + k];
                kind = Basis::Kind::Slack;
                arc = k;
            }
            if(arcs[k].cap != kInf && arcs[k].cap - y[kFlights + k] < reduced)
            {
                reduced = arcs[k].cap - y[kFlights + k];
                kind = Basis::Kind::Relief;
                arc = k;
            }
        }
        double cost = 0;
        std::ranges::fill(column, 0.0);
        if(arc != A)
        {
            column[kFlights + arc] = kind == Basis::Kind::Slack ? -1.0 : 1.0;
            cost = kind == Basis::Kind::Slack ? 0.0 : arcs[arc].cap;
        }
        else
        {
            // The prices are in their box: their value, and the walk and the route they price out.
            for(std::size_t k = 0; k < A; ++k)
            {
                mu[k] = std::clamp(y[kFlights + k], 0.0, arcs[k].cap);
                w[k] = arcs[k].land - mu[k];
            }
            out.work += oracles.work();
            const double V = oracles.walk(w, count);
            const double rho = oracles.route(mu, use);
            const double value = in.p * V + in.t * rho;
            if(value > goal + kReduced && mu != lastTried)
            {
                lastTried = mu;
                consider(mu);
                // A small denominator ends the search; with a larger one the program goes
                // on to its optimum, whose prices often have a smaller one.
                if(out.proof && out.proof->q <= kSmallDenominator)
                    return out;
            }
            // Reduced costs with the duals themselves, not the clamped prices.
            double walkCost = 0, walkReduced = -y[kPlanes], routeReduced = routeCost - y[kPassengers];
            for(std::size_t k = 0; k < A; ++k)
            {
                walkCost += arcs[k].land * count[k];
                walkReduced -= y[kFlights + k] * count[k];
                routeReduced += y[kFlights + k] * use[k];
            }
            walkReduced += walkCost;
            const double leftReduced = left - y[kPassengers];
            reduced = -kReduced;
            bool found = false;
            if(walkReduced < reduced)
            {
                reduced = walkReduced;
                kind = Basis::Kind::Walk;
                found = true;
            }
            if(routeReduced < reduced)
            {
                reduced = routeReduced;
                kind = Basis::Kind::Route;
                found = true;
            }
            if(leftReduced < reduced)
            {
                reduced = leftReduced;
                kind = Basis::Kind::LeftBehind;
                found = true;
            }
            if(!found)
            {
                // No column prices out. The duals were updated pivot after pivot: factorise the
                // basis again and look once more before believing it.
                if(since > 0)
                {
                    if(!refactor())
                        return out;
                    continue;
                }
                // Optimal for this cost of the passengers left behind. If some are, the cost was
                // too low to be above every price of a route: raise it and go on.
                if(costs && B.valueOf(Basis::Kind::LeftBehind) > 1e-5 && raised < 16)
                {
                    left *= 4.0;
                    ++raised;
                    B.setCost(Basis::Kind::LeftBehind, left);
                    B.duals(y);
                    continue;
                }
                // The optimum: these prices have the best value. If it reached the goal and no
                // denominator gave a proof, the ascent may still find other prices.
                out.finished = !out.proof && value <= goal + kReduced;
                if(costs)
                    out.optimum = value;
                return out;
            }
            if(kind == Basis::Kind::Walk)
            {
                column[kPlanes] = 1.0;
                for(std::size_t k = 0; k < A; ++k)
                    column[kFlights + k] = count[k];
                cost = walkCost;
            }
            else if(kind == Basis::Kind::Route)
            {
                column[kPassengers] = 1.0;
                for(std::size_t k = 0; k < A; ++k)
                    column[kFlights + k] = -use[k];
                cost = routeCost;
            }
            else
            {
                column[kPassengers] = 1.0;
                cost = left;
            }
        }
        out.work += perPivot;
        if(!B.enter(column, cost, kind, reduced, y, u))
        {
            held.reset();
            return out;
        }
        ++out.pivots;
        if(++since >= kRefactor && !refactor())
            return out;
    }
}

PricePrograms::PricePrograms(const Instance& instance, const PriceSearchOptions& options, const std::vector<CentralEntry>& listed)
    : state_(std::make_unique<State>(instance, options, listed))
{
}
PricePrograms::~PricePrograms() = default;
PricePrograms::PricePrograms(PricePrograms&&) noexcept = default;
PricePrograms& PricePrograms::operator=(PricePrograms&&) noexcept = default;

PriceProgram PricePrograms::solve(Time level, std::optional<Cost> target, std::uint64_t work) { return state_->solve(level, target, work); }

PriceProgram solvePriceProgram(const Instance& instance, Time level, std::optional<Cost> target, const PriceSearchOptions& options,
                               const std::vector<CentralEntry>& listed)
{
    return PricePrograms(instance, options, listed).solve(level, target, options.programWork);
}
} // namespace zeno
