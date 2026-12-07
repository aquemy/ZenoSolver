#pragma once
// Exact GMP port of the original dyadic M=2 preparation. All geometry and
// lattice intermediates are arbitrary precision; bounded loop indices and
// diagnostic counters are the only native integers.
#include "factoring_common.hpp"
#include <algorithm>
#include <set>
#include <utility>

namespace zf {
struct PanelRecord {
    Z left, right, a, b, lower, upper;
    bool singleton = false;
};
struct Preparation {
    std::vector<PanelRecord> panels;
    std::vector<Row> layers;
    std::vector<Row> selected;
    Work geometry, layout;
    std::optional<Z> singleton_factor;
};

using GeomDirection = std::array<Z, 2>;
using GeomPoint = std::array<Q, 2>;
using GeomTriangle = std::array<GeomPoint, 3>;

inline void geom_count(Work& work, const std::string& name) {
    auto& value = work[name];
    if (value == std::numeric_limits<std::uint64_t>::max())
        throw std::overflow_error("geometry counter overflow: " + name);
    ++value;
}
inline Q geom_ratio(const Z& numerator, const Z& denominator) {
    if (denominator == 0) throw std::invalid_argument("zero geometry denominator");
    Q value(numerator, denominator);
    value.canonicalize();
    return value;
}
inline Z geom_abs(const Z& value) { return value < 0 ? Z(-value) : value; }
inline Z geom_dot(const GeomDirection& first, const GeomDirection& second) {
    return first[0]*second[0] + first[1]*second[1];
}
inline GeomDirection geom_subtract(const GeomDirection& first, const Z& scale,
                                   const GeomDirection& second) {
    return {Z(first[0]-scale*second[0]), Z(first[1]-scale*second[1])};
}
inline GeomDirection geom_primitive(GeomDirection direction) {
    const Z common = gcdz(direction[0], direction[1]);
    if (common == 0) throw std::invalid_argument("zero width direction");
    direction[0] /= common;
    direction[1] /= common;
    if (direction[0] < 0 || (direction[0] == 0 && direction[1] < 0)) {
        direction[0] = -direction[0];
        direction[1] = -direction[1];
    }
    return direction;
}
inline std::pair<GeomDirection, GeomDirection> geom_gauss_preimages(
        GeomDirection first, GeomDirection second, Work& work) {
    if (first[0]*second[1] == first[1]*second[0])
        throw std::invalid_argument("singular triangle");
    GeomDirection first_direction{Z(1), Z(0)}, second_direction{Z(0), Z(1)};
    for (;;) {
        geom_count(work, "width_gauss_steps");
        if (geom_dot(first, first) > geom_dot(second, second)) {
            std::swap(first, second);
            std::swap(first_direction, second_direction);
        }
        const Z norm = geom_dot(first, first);
        // Python's // is floor division. Exact half-integers round toward +infinity.
        const Z quotient = floor_div(2*geom_dot(first, second)+norm, 2*norm);
        if (quotient == 0) return {first_direction, second_direction};
        second = geom_subtract(second, quotient, first);
        second_direction = geom_subtract(second_direction, quotient, first_direction);
    }
}
struct GeomWidth {
    GeomDirection normal;
    Q low, high;
};
inline GeomWidth geom_minimum_width(const GeomTriangle& vertices, Work& work) {
    std::array<GeomPoint, 2> edges;
    Z denominator = 1;
    for (std::size_t i = 0; i < 2; ++i) {
        for (std::size_t j = 0; j < 2; ++j) {
            edges[i][j] = vertices[i+1][j]-vertices[0][j];
            const Z term = edges[i][j].get_den();
            denominator = (denominator/gcdz(denominator, term))*term;
        }
    }
    GeomDirection first, second;
    for (std::size_t i = 0; i < 2; ++i) {
        first[i] = edges[i][0].get_num()*(denominator/edges[i][0].get_den());
        second[i] = edges[i][1].get_num()*(denominator/edges[i][1].get_den());
    }
    const auto reduced = geom_gauss_preimages(first, second, work);
    std::set<GeomDirection> directions;
    for (int i = -3; i <= 3; ++i) {
        for (int j = -3; j <= 3; ++j) {
            if (i == 0 && j == 0) continue;
            directions.insert(geom_primitive({
                Z(i*reduced.first[0]+j*reduced.second[0]),
                Z(i*reduced.first[1]+j*reduced.second[1])}));
        }
    }
    std::optional<Z> best;
    GeomDirection normal{Z(0), Z(0)};
    // Sorted primitive directions and strict improvement reproduce tuple ties.
    for (const auto& direction : directions) {
        geom_count(work, "width_direction_tests");
        const Z s = first[0]*direction[0]+second[0]*direction[1];
        const Z t = first[1]*direction[0]+second[1]*direction[1];
        const Z width = std::max({geom_abs(s), geom_abs(t), geom_abs(Z(s-t))});
        if (!best || width < *best) {
            best = width;
            normal = direction;
        }
    }
    if (!best) throw std::runtime_error("empty width-direction search");
    Q low = normal[0]*vertices[0][0]+normal[1]*vertices[0][1], high = low;
    for (std::size_t i = 1; i < 3; ++i) {
        const Q projection = normal[0]*vertices[i][0]+normal[1]*vertices[i][1];
        if (projection < low) low = projection;
        if (projection > high) high = projection;
    }
    return {normal, low, high};
}
inline GeomTriangle geom_triangle(const Z& n, const Z& left, const Z& right,
                                   const Z& ybase) {
    const std::array<GeomPoint, 3> physical{{
        {Q(left), geom_ratio(n, left)},
        {Q(right), geom_ratio(n, right)},
        {geom_ratio(2*left*right, left+right), geom_ratio(2*n, left+right)}
    }};
    GeomTriangle vertices;
    for (std::size_t i = 0; i < 3; ++i) {
        const Q u = (physical[i][0]-1)/2;
        const Q v = (physical[i][1]-ybase-2*u)/4;
        vertices[i] = {u, v};
    }
    return vertices;
}
inline std::pair<PanelRecord, Row> geom_prepare_panel(
        const Z& n, const Z& left, const Z& right, const Z& ybase,
        bool screen, Work& geometry) {
    if (left < 2 || right <= left)
        throw std::invalid_argument("invalid nonsingleton dyadic panel");
    if (screen) geom_count(geometry, "screen_tests");
    GeomWidth width;
    if (screen && n*(right-left) > 2*left*right*(left+right)) {
        geom_count(geometry, "screen_passes");
        width = {{Z(1), Z(0)}, geom_ratio(left-1, 2), geom_ratio(right-1, 2)};
    } else {
        width = geom_minimum_width(geom_triangle(n, left, right, ybase), geometry);
    }
    const Z lower = -floor_div(-width.low.get_num(), width.low.get_den());
    const Z upper = floor_div(width.high.get_num(), width.high.get_den());
    const Z a = width.normal[0], b = width.normal[1];
    const Z physical_a = 2*a-b;
    const Z c0 = 4*lower+physical_a+b*ybase;
    const Z count = upper >= lower ? Z(upper-lower+1) : Z(0);
    return {{left, right, a, b, lower, upper, false},
            {physical_a, b, c0, count}};
}

struct GeomNormalized {
    Row row;
    int card, shift;
};
inline std::vector<Row> geom_split_layers(const Z& n, const std::vector<Row>& layers,
                                          Work& work) {
    // Deliberately reproduce all nine pair trials and every per-pair line trial.
    // Normalize every nonempty row first, just as the Python helper does.
    std::vector<std::pair<int, int>> pairs;
    for (int x = 0; x < 3; ++x) {
        for (int y = 0; y < 3; ++y) {
            geom_count(work, "modular_pair_trials");
            if (mod(Z(x*y)-n, 3) == 0) pairs.emplace_back(x, y);
        }
    }
    std::vector<GeomNormalized> normalized;
    for (const auto& row : layers) {
        if (row[3] < 0 || (row[0] == 0 && row[1] == 0))
            throw std::invalid_argument("invalid physical width row");
        if (row[3] == 0) continue;
        std::array<bool, 3> allowed{false, false, false};
        int card = 0;
        for (int r = 0; r < 3; ++r) {
            geom_count(work, "mask_trials");
            for (const auto& pair : pairs) {
                geom_count(work, "modular_line_tests");
                const bool admitted = mod(row[0]*pair.first+row[1]*pair.second-row[2]-4*r, 3) == 0;
                allowed[r] = admitted || allowed[r];
            }
            if (allowed[r]) ++card;
        }
        if (card != 1 && card != 2)
            throw std::runtime_error("unit mask did not have one or two residues");
        int shift = -1;
        for (int candidate = 0; candidate < 3 && shift < 0; ++candidate) {
            std::array<bool, 3> shifted{false, false, false};
            for (int r = 0; r < 3; ++r) if (allowed[r]) shifted[(r+candidate)%3] = true;
            const std::array<bool, 3> target{false, true, card == 2};
            if (shifted == target) shift = candidate;
        }
        if (shift < 0) throw std::runtime_error("unit mask normalization failed");
        normalized.push_back({row, card, shift});
    }
    std::vector<Row> selected;
    for (const auto& entry : normalized) {
        for (int residue = 0; residue < 3; ++residue) {
            geom_count(work, "split_residue_trials");
            const int shifted = (residue+entry.shift)%3;
            if (shifted == 1 || (entry.card == 2 && shifted == 2)) {
                geom_count(work, "admitted_residues");
                if (Z(residue) < entry.row[3]) {
                    selected.push_back({entry.row[0], entry.row[1],
                        Z(entry.row[2]+4*residue),
                        Z(1+floor_div(entry.row[3]-1-residue, 3))});
                    geom_count(work, "nonempty_split_groups");
                }
            }
        }
    }
    return selected;
}
inline Preparation prepare(const Z& n, bool screen) {
    if (n < 3 || mod(n, 2) == 0 || mod(n, 3) == 0)
        throw std::invalid_argument("preparation requires odd N >= 3 coprime to three");
    Preparation result;
    result.geometry["width_gauss_steps"] = 0;
    result.geometry["width_direction_tests"] = 0;
    if (screen) {
        result.geometry["screen_tests"] = 0;
        result.geometry["screen_passes"] = 0;
    }
    const Z limit = isqrtz(n), ybase = mod(n, 4);
    for (Z left = 2; left <= limit; left *= 2) {
        const Z twice_minus_one = 2*left-1;
        const Z right = twice_minus_one < limit ? twice_minus_one : limit;
        if (left == right) {
            result.panels.push_back({left, right, Z(0), Z(0), Z(0), Z(0), true});
            if (mod(n, left) == 0) {
                result.singleton_factor = left;
                return result;
            }
        } else {
            const auto panel = geom_prepare_panel(n, left, right, ybase, screen, result.geometry);
            result.panels.push_back(panel.first);
            result.layers.push_back(panel.second);
        }
    }
    result.selected = geom_split_layers(n, result.layers, result.layout);
    return result;
}
} // namespace zf
