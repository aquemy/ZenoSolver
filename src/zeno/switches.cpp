#include <zeno/switches.hpp>

#include <stdexcept>

namespace zeno
{
namespace
{
struct Entry
{
    std::string_view name;
    bool Switches::* member;
};

/// One entry per field of Switches, in declaration order.
const std::vector<Entry>& registry()
{
    static const std::vector<Entry> entries{
        {"forest-prune", &Switches::forestPrune},
        {"forest-merge", &Switches::forestMerge},
        {"thread-pool", &Switches::threadPool},
        {"step-functions", &Switches::stepFunctions},
        {"role-dp", &Switches::roleDp},
        {"schedule-search", &Switches::scheduleSearch},
        {"gap-search", &Switches::gapSearch},
        {"table-merge", &Switches::tableMerge},
        {"balanced-first", &Switches::balancedFirst},
        {"price-bound", &Switches::priceBound},
        {"price-program", &Switches::priceProgram},
        {"price-central", &Switches::priceCentral},
        {"one-plane", &Switches::onePlane},
        {"run-configs", &Switches::runConfigs},
        {"thread-configs", &Switches::threadConfigs},
    };
    return entries;
}

bool parseState(std::string_view name, std::string_view value)
{
    if(value == "on")
        return true;
    if(value == "off")
        return false;
    throw std::invalid_argument("--switches: " + std::string(name) + " takes on or off, got '" + std::string(value) + "'");
}
} // namespace

std::vector<std::string_view> switchNames()
{
    std::vector<std::string_view> names;
    for(const Entry& e : registry())
        names.push_back(e.name);
    return names;
}

void applySwitches(Switches& switches, std::string_view list)
{
    while(!list.empty())
    {
        const auto comma = list.find(',');
        const std::string_view item = list.substr(0, comma);
        list = comma == std::string_view::npos ? std::string_view{} : list.substr(comma + 1);
        if(item.empty())
            continue;
        const auto eq = item.find('=');
        if(eq == std::string_view::npos)
            throw std::invalid_argument("--switches: expected name=on or name=off, got '" + std::string(item) + "'");
        const std::string_view name = item.substr(0, eq);
        const bool state = parseState(name, item.substr(eq + 1));
        if(name == "all")
        {
            for(const Entry& e : registry())
                switches.*e.member = state;
            continue;
        }
        bool known = false;
        for(const Entry& e : registry())
            if(e.name == name)
            {
                switches.*e.member = state;
                known = true;
            }
        if(!known)
        {
            std::string names;
            for(const Entry& e : registry())
                names += " " + std::string(e.name);
            throw std::invalid_argument("--switches: unknown switch '" + std::string(name) + "' (known: all" + names + ")");
        }
    }
}

std::string describeSwitches(const Switches& switches)
{
    std::string out;
    for(const Entry& e : registry())
    {
        if(!out.empty())
            out += ",";
        out += std::string(e.name) + (switches.*e.member ? "=on" : "=off");
    }
    return out;
}
} // namespace zeno
