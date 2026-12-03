#include <zeno/solve.hpp>
#include <iostream>
#include <stdexcept>

// Input per case: p t n, then n durations and n costs. Output the complete front.
int main() {
    int p, t, n;
    while (std::cin >> p >> t >> n) {
        try {
            if (n < 1 || n > 1000) throw std::invalid_argument("invalid city count");
            zeno::Instance instance;
            instance.p = p;
            instance.t = t;
            instance.d.resize(n);
            instance.c.resize(n);
            for (auto& x : instance.d) if (!(std::cin >> x)) return 2;
            for (auto& x : instance.c) if (!(std::cin >> x)) return 2;
            instance.dbar = instance.d;
            instance.validate();
            zeno::SolveOptions options;
            options.threads = 1;
            options.plans = true; // The library also constructs and checks every witness plan.
            const auto result = zeno::solveFront(instance, options);
            std::cout << result.front.size() << '\n';
            for (const auto& point : result.front)
                std::cout << point.makespan << ' ' << point.cost << '\n';
            std::cout.flush();
        } catch (const std::exception& e) {
            std::cerr << e.what() << '\n';
            return 1;
        }
    }
}
