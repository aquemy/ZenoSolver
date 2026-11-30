#pragma once

#include <zeno/instance.hpp>
#include <zeno/ns.hpp>
#include <zeno/solve.hpp>

#include <iosfwd>
#include <string>

namespace zeno
{
/// Version of the schema that writeStatsJson follows (doc/stats-json.md). It
/// changes when a field changes meaning or disappears, not when one is added.
inline constexpr int kStatsJsonVersion = 1;

/// The build that computed the statistics.
struct BuildInfo
{
    std::string commit; ///< git commit of the sources at build time; empty when unknown (then left out)
    bool dirty = false; ///< tracked files differed from that commit
};

/// The statistics of a symmetric front (solveFront) as one JSON object
/// (doc/stats-json.md): the counters of `zeno --stats`, the front, whether it
/// is certified for the instance's central flights, as `zeno` reports it on
/// stderr, and one record per gap with the relaxation L at its level
/// (symmetricGapStats). It reads the result only; L is recomputed.
/// L runs on `threads` threads (0: hardware concurrency).
void writeStatsJson(std::ostream& out, const Instance& instance, const SolveResult& result, const BuildInfo& build = {}, unsigned threads = 0);

/// The same for a non-symmetric bracket (solveBracket): the flights facts of
/// `zeno --stats`, and one record per gap with the bound that closed it and
/// every bound computed for it (BracketResult::gapBounds).
void writeStatsJson(std::ostream& out, const Instance& instance, const BracketResult& result, const BuildInfo& build = {});
} // namespace zeno
