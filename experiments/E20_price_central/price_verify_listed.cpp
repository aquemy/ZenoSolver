// E20's verifier of given prices on listed central flights (Proposition 3.8, Theorem 8.13): the
// checkers' evaluation (zeno::evaluatePrice) and nothing else. Nothing is searched here.
//
//   price_verify_listed D DBAR C T P CENTRAL QUERY...
//
// D, DBAR, C: comma-separated lists; CENTRAL: the listed central flights `I-J-DURATION,...` (cities
// 1..n, I < J), or `-` for none (the least central table that (T) allows, as E18's price_verify);
// QUERY: `gap:LEVEL:Q:PRICES` (a bound on the cost of the plans of makespan at most LEVEL) or
// `fast:LEVEL:Q:PRICES` (no plan of makespan at most LEVEL), with Q the denominator and PRICES a list
// `FROM-TO-PRICE,...` (locations 0 = C_I, 1..n the cities, n + 1 = C_G; a flight not listed has
// price 0; the list may be empty). One output line per query:
//   gap LEVEL Q verified|unverified BOUND        (BOUND: the verified bound, `inf` if no plan, or -)
//   fast LEVEL Q verified|unverified infeasible|open
// The evaluation is on the table that gives a listed pair of cities its listed duration and every
// other pair the least duration that (T) allows, as in both checkers for the kind `price-central`.
// Linked against build/release/libzeno_core.a.
#include <zeno/flights.hpp>

#include <iostream>
#include <sstream>
#include <string>
#include <vector>

namespace
{
std::vector<std::int64_t> list(const std::string& text, char separator = ',')
{
    std::vector<std::int64_t> out;
    std::stringstream in(text);
    for(std::string item; std::getline(in, item, separator);)
        out.push_back(std::stoll(item));
    return out;
}
} // namespace

int main(int argc, char** argv)
{
    if(argc < 7)
    {
        std::cerr << "usage: price_verify_listed D DBAR C T P CENTRAL QUERY...\n";
        return 2;
    }
    zeno::Instance in;
    in.d = list(argv[1]);
    in.dbar = list(argv[2]);
    in.c = list(argv[3]);
    in.t = std::stoi(argv[4]);
    in.p = std::stoi(argv[5]);
    in.validate();
    std::vector<zeno::CentralEntry> listed;
    if(std::string(argv[6]) != "-")
    {
        std::stringstream entries(argv[6]);
        for(std::string item; std::getline(entries, item, ',');)
        {
            const std::vector<std::int64_t> f = list(item, '-');
            if(f.size() != 3)
            {
                std::cerr << "bad central flight " << item << "\n";
                return 2;
            }
            listed.push_back({static_cast<int>(f[0]) - 1, static_cast<int>(f[1]) - 1, f[2]});
        }
    }
    for(int a = 7; a < argc; ++a)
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
            const std::vector<std::int64_t> f = list(item, '-');
            if(f.size() != 3)
            {
                std::cerr << "bad price " << item << "\n";
                return 2;
            }
            proof.prices.push_back({static_cast<int>(f[0]), static_cast<int>(f[1]), f[2]});
        }
        const zeno::PriceEvaluation e = zeno::evaluatePrice(in, proof, kind == "gap", listed);
        std::cout << kind << " " << level << " " << q << " " << (e.verified ? "verified" : "unverified") << " ";
        if(kind == "gap")
            std::cout << (!e.verified ? std::string("-") : zeno::isInf(e.bound) ? std::string("inf") : std::to_string(e.bound));
        else
            std::cout << (e.infeasible ? "infeasible" : "open");
        std::cout << "\n";
    }
    return 0;
}
