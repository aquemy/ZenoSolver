// E14's probe of the price bound (Proposition 3.8): the solver's own search (zeno::searchPrices) at
// given levels, with targets chosen by the experiment, and the checkers' evaluation of what it finds.
//
//   price_probe D DBAR C T P ITERATIONS QUERY...
//
// D, DBAR, C: comma-separated lists; QUERY: `gap:LEVEL:TARGET` (prices whose bound reaches TARGET
// for the plans of makespan at most LEVEL) or `fast:LEVEL` (prices that rule out every plan of
// makespan at most LEVEL). One output line per query:
//   gap LEVEL TARGET found|none BOUND ITERATIONS          (BOUND: the verified bound, or -)
//   fast LEVEL found|none ITERATIONS
// The bound is evaluatePrice's on the least central table that (T) allows, the computation of both
// checkers. Linked against build/release/libzeno_core.a.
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
    if(argc < 7)
    {
        std::cerr << "usage: price_probe D DBAR C T P ITERATIONS QUERY...\n";
        return 2;
    }
    zeno::Instance in;
    in.d = list(argv[1]);
    in.dbar = list(argv[2]);
    in.c = list(argv[3]);
    in.t = std::stoi(argv[4]);
    in.p = std::stoi(argv[5]);
    in.validate();
    zeno::PriceSearchOptions options;
    options.iterations = std::stoi(argv[6]);
    options.work = ~std::uint64_t{0} / 4; // the experiment's instances are small: no budget cap
    options.evaluationWork = ~std::uint64_t{0} / 4;
    for(int a = 7; a < argc; ++a)
    {
        std::stringstream query(argv[a]);
        std::string kind, level, target;
        std::getline(query, kind, ':');
        std::getline(query, level, ':');
        std::getline(query, target, ':');
        if(kind == "gap")
        {
            const zeno::PriceSearch s = zeno::searchPrices(in, std::stoll(level), zeno::Cost{std::stoll(target)}, options);
            std::cout << "gap " << level << " " << target << " " << (s.proof ? "found" : "none") << " ";
            if(s.proof)
            {
                const zeno::PriceEvaluation e = zeno::evaluatePrice(in, *s.proof, true);
                if(!e.verified)
                {
                    std::cerr << "a proof of the search fails its evaluation: " << e.error << "\n";
                    return 1;
                }
                std::cout << (zeno::isInf(e.bound) ? std::string("inf") : std::to_string(e.bound));
            }
            else
                std::cout << "-";
            std::cout << " " << s.iterations << "\n";
        }
        else if(kind == "fast")
        {
            const zeno::PriceSearch s = zeno::searchPrices(in, std::stoll(level), std::nullopt, options);
            if(s.proof && !zeno::evaluatePrice(in, *s.proof, false).infeasible)
            {
                std::cerr << "an infeasibility proof of the search fails its evaluation\n";
                return 1;
            }
            std::cout << "fast " << level << " " << (s.proof ? "found" : "none") << " " << s.iterations << "\n";
        }
        else
        {
            std::cerr << "unknown query " << argv[a] << "\n";
            return 2;
        }
    }
    return 0;
}
