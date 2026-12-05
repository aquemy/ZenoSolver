// E21's probe of the search of the thread configurations with other work limits: the solver's
// bracket (zeno::solveBracket, one thread) with SolveOptions::threadWork and threadSetWork set from
// the command line, which `zeno` does not expose. Nothing else differs from the default command.
//
//   thread_probe D DBAR C T P CENTRAL WORK SETWORK REFINE_SECONDS
//
// D, DBAR, C: comma-separated lists; CENTRAL: the rows of the central table, `a,b,c;d,e,f;...`.
// Output: one line `point COST MAKESPAN` per achieved point, by increasing makespan, then
//   thread searched 0|1 complete 0|1 work_cut 0|1 sets_cut N work W points K
// Linked against build/release/libzeno_core.a.
#include <zeno/ns.hpp>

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
    if(argc != 10)
    {
        std::cerr << "usage: thread_probe D DBAR C T P CENTRAL WORK SETWORK REFINE_SECONDS\n";
        return 2;
    }
    zeno::Instance in;
    in.d = list(argv[1]);
    in.dbar = list(argv[2]);
    in.c = list(argv[3]);
    in.t = std::stoi(argv[4]);
    in.p = std::stoi(argv[5]);
    zeno::FlightTable table;
    {
        std::stringstream rows(argv[6]);
        for(std::string row; std::getline(rows, row, ';');)
            table.push_back(list(row));
    }
    in.central = table;
    in.validate();
    zeno::SolveOptions options;
    options.threads = 1;
    options.threadWork = std::stoull(argv[7]);
    options.threadSetWork = std::stoull(argv[8]);
    options.refineSeconds = std::stod(argv[9]);
    const zeno::BracketResult result = zeno::solveBracket(in, options);
    for(const zeno::FrontPoint& q : result.upper)
        std::cout << "point " << q.cost << " " << q.makespan << "\n";
    const auto& ts = result.thread;
    std::size_t points = 0;
    for(char flag : result.threadPoint)
        points += flag != 0;
    std::cout << "thread searched " << ts.searched << " complete " << ts.complete << " work_cut " << ts.workCut << " sets_cut " << ts.setsCut
              << " work " << ts.work << " points " << points << "\n";
    return 0;
}
