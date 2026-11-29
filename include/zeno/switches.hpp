#pragma once

#include <string>
#include <string_view>
#include <vector>

namespace zeno
{
/// Run-time switches of the algorithmic optimisations, for ablation
/// benchmarks (bench/tools/ablation.py): the same binary times each
/// optimisation alone, against all of them off. Every optimisation is exact:
/// a switch changes the work done, never the front, nor the soundness of a
/// bracket. All switches default to on.
struct Switches
{
};

/// The switch names, as `applySwitches` and `zeno --switches` take them.
[[nodiscard]] std::vector<std::string_view> switchNames();

/// Applies a comma-separated list of `name=on` or `name=off` to `switches`,
/// left to right; the name `all` sets every switch. Throws
/// std::invalid_argument on an unknown name or value.
void applySwitches(Switches& switches, std::string_view list);

/// The switches as `name=on,name=off,...`, in the order of switchNames().
[[nodiscard]] std::string describeSwitches(const Switches& switches);
} // namespace zeno
