// E18's verifier of given prices (Proposition 3.8): the checkers' evaluation (zeno::evaluatePrice) of
// prices that the experiment extracted from a linear program. Nothing is searched here.
//
//   price_verify D DBAR C T P QUERY...
//
// D, DBAR, C: comma-separated lists; QUERY: `gap:LEVEL:Q:PRICES` (a bound on the cost of the plans of
// makespan at most LEVEL) or `fast:LEVEL:Q:PRICES` (no plan of makespan at most LEVEL), with Q the
// denominator and PRICES a list `FROM-TO-PRICE,...` (locations 0 = C_I, 1..n the cities, n + 1 = C_G; a
// flight not listed has price 0; the list may be empty). One output line per query:
//   gap LEVEL Q verified|unverified BOUND        (BOUND: the verified bound, `inf` if no plan, or -)
//   fast LEVEL Q verified|unverified infeasible|open
// The evaluation is on the least central table that (T) allows, as in both checkers. Linked against
// build/release/libzeno_core.a.
#include <zeno/flights.hpp>

#include <iostream>
#include <sstream>
#include <string>
#include <vector>

namespace
{
std::vector<std::int64_t> list(const std::string& text)
{
    std::vector<std::int64_t> out;
    std::stringstream in(text);
    for(std::string item; std::getline(in, item, ',');)
        out.push_back(std::stoll(item));
    return out;
}
} // namespace

int main(int argc, char** argv)
{
    if(argc < 6)
    {
        std::cerr << "usage: price_verify D DBAR C T P QUERY...\n";
        return 2;
    }
    zeno::Instance in;
    in.d = list(argv[1]);
    in.dbar = list(argv[2]);
    in.c = list(argv[3]);
    in.t = std::stoi(argv[4]);
    in.p = std::stoi(argv[5]);
    in.validate();
    for(int a = 6; a < argc; ++a)
    {
        std::stringstream query(argv[a]);
        std::string kind, level, q, prices;
        std::getline(query, kind, ':');
        std::getline(query, level, ':');
        std::getline(query, q, ':');
        std::getline(query, prices, ':');
        if(kind != "gap" && kind != "fast")
        {
            std::cerr << "unknown query " << argv[a] << "\n";
            return 2;
        }
        zeno::PriceProof proof;
        proof.level = std::stoll(level);
        proof.q = std::stoll(q);
        std::stringstream items(prices);
        for(std::string item; std::getline(items, item, ',');)
        {
            std::stringstream fields(item);
            std::string from, to, price;
            std::getline(fields, from, '-');
            std::getline(fields, to, '-');
            std::getline(fields, price, '-');
            proof.prices.push_back({std::stoi(from), std::stoi(to), std::stoll(price)});
        }
        const zeno::PriceEvaluation e = zeno::evaluatePrice(in, proof, kind == "gap");
        std::cout << kind << " " << level << " " << q << " " << (e.verified ? "verified" : "unverified") << " ";
        if(kind == "gap")
            std::cout << (!e.verified ? std::string("-") : zeno::isInf(e.bound) ? std::string("inf") : std::to_string(e.bound));
        else
            std::cout << (e.infeasible ? "infeasible" : "open");
        std::cout << "\n";
    }
    return 0;
}
