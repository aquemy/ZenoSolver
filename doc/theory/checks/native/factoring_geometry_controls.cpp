// Deterministic line-oriented differential harness for factoring_geometry.hpp.
// Inputs: "prepare N screen", or "width x0 y0 x1 y1 x2 y2" (rational strings).
// Integer/rational geometry values are serialized as strings without truncation.
#include "factoring_geometry.hpp"
#include <iostream>

namespace {
using namespace zf;
void integer(const Z& value) { std::cout << '"' << value << '"'; }
void rational(const Q& value) { std::cout << '"' << value << '"'; }
void rows(const std::vector<Row>& values) {
    std::cout << '[';
    bool comma = false;
    for (const auto& row : values) {
        if (comma) std::cout << ',';
        comma = true;
        std::cout << '[';
        for (std::size_t i = 0; i < row.size(); ++i) {
            if (i) std::cout << ',';
            integer(row[i]);
        }
        std::cout << ']';
    }
    std::cout << ']';
}
void work(const Work& values) {
    std::cout << '{';
    bool comma = false;
    for (const auto& entry : values) {
        if (comma) std::cout << ',';
        comma = true;
        std::cout << '"' << entry.first << "\":" << entry.second;
    }
    std::cout << '}';
}
void preparation(const Preparation& value) {
    std::cout << "{\"panels\":[";
    bool comma = false;
    for (const auto& panel : value.panels) {
        if (comma) std::cout << ',';
        comma = true;
        std::cout << "{\"left\":";
        integer(panel.left);
        std::cout << ",\"right\":";
        integer(panel.right);
        if (panel.singleton) {
            std::cout << ",\"kind\":\"singleton\"}";
        } else {
            std::cout << ",\"kind\":\"prime_exclusion\",\"normal\":[";
            integer(panel.a);
            std::cout << ',';
            integer(panel.b);
            std::cout << "],\"lower\":";
            integer(panel.lower);
            std::cout << ",\"upper\":";
            integer(panel.upper);
            std::cout << '}';
        }
    }
    std::cout << "],\"layers\":";
    rows(value.layers);
    std::cout << ",\"selected\":";
    rows(value.selected);
    std::cout << ",\"geometry\":";
    work(value.geometry);
    std::cout << ",\"layout\":";
    work(value.layout);
    std::cout << ",\"singleton_factor\":";
    if (value.singleton_factor) integer(*value.singleton_factor);
    else std::cout << "null";
    std::cout << '}';
}
} // namespace

int main() {
    std::string command;
    while (std::cin >> command) {
        try {
            if (command == "prepare") {
                std::string text;
                int screen;
                if (!(std::cin >> text >> screen) || (screen != 0 && screen != 1))
                    throw std::invalid_argument("malformed preparation request");
                preparation(zf::prepare(Z(text), screen == 1));
            } else if (command == "width") {
                GeomTriangle vertices;
                for (auto& point : vertices) {
                    for (auto& coordinate : point) {
                        std::string text;
                        if (!(std::cin >> text)) throw std::invalid_argument("missing rational coordinate");
                        coordinate = Q(text);
                        if (coordinate.get_den() == 0) throw std::invalid_argument("zero rational denominator");
                        coordinate.canonicalize();
                    }
                }
                Work measured{{"width_gauss_steps", 0}, {"width_direction_tests", 0}};
                const auto value = geom_minimum_width(vertices, measured);
                std::cout << "{\"normal\":[";
                integer(value.normal[0]);
                std::cout << ',';
                integer(value.normal[1]);
                std::cout << "],\"low\":";
                rational(value.low);
                std::cout << ",\"high\":";
                rational(value.high);
                std::cout << ",\"work\":";
                work(measured);
                std::cout << '}';
            } else {
                throw std::invalid_argument("unknown control command");
            }
        } catch (const std::exception&) {
            // A stable marker is enough to test rejection, without path-dependent diagnostics.
            std::cout << "{\"error\":true}";
        }
        std::cout << '\n';
        if (!std::cin) return 1;
    }
}
