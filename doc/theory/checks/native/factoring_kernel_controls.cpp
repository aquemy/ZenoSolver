#include "factoring_kernel.hpp"
#include <iostream>
#include <sstream>
using namespace zf;
void work_json(const Work& work) {
    std::cout << "{";
    bool first = true;
    for (const auto& [key, value] : work) {
        if (!first) std::cout << ",";
        first = false;
        std::cout << '"' << key << "\":" << value;
    }
    std::cout << "}";
}
void vector_json(const std::vector<Z>& values, const Work& work) {
    std::cout << "{\"values\":[";
    for (std::size_t i = 0; i < values.size(); ++i) {
        if (i) std::cout << ",";
        std::cout << values[i];
    }
    std::cout << "],\"work\":";
    work_json(work);
    std::cout << "}";
}
std::vector<Z> read_vector(std::istream& in, std::size_t length) {
    if (length > 1000000) throw std::invalid_argument("harness vector too large");
    std::vector<Z> out(length);
    for (auto& x : out) if (!(in >> x)) throw std::invalid_argument("bad vector token");
    return out;
}
int main() {
    std::string line;
    while (std::getline(std::cin, line)) {
        try {
            std::istringstream in(line);
            char mode;
            if (!(in >> mode)) throw std::invalid_argument("empty command");
            if (mode == 'B') {
                Z n, alpha;
                std::uint64_t step;
                std::size_t length;
                if (!(in >> n >> step >> alpha >> length)) throw std::invalid_argument("invalid command header");
                if (length > 1000000) throw std::invalid_argument("harness rows too large");
                std::vector<Row> rows(length);
                for (auto& row : rows)
                    for (auto& x : row) if (!(in >> x)) throw std::invalid_argument("bad row token");
                auto result = batch(n, rows, step, alpha);
                std::cout << "{\"status\":\"" << result.status << "\",\"factor\":";
                if (result.factor) std::cout << *result.factor; else std::cout << "null";
                std::cout << ",\"reason\":";
                if (result.reason) std::cout << '"' << *result.reason << '"'; else std::cout << "null";
                std::cout << ",\"work\":";
                work_json(result.work);
                std::cout << "}";
            } else if (mode == 'P') {
                Z modulus;
                std::size_t left, right;
                if (!(in >> modulus >> left >> right)) throw std::invalid_argument("invalid command header");
                auto a = read_vector(in, left), b = read_vector(in, right);
                Work work;
                vector_json(polynomial_multiply(a, b, modulus, &work), work);
            } else if (mode == 'R') {
                Z modulus;
                std::size_t count;
                if (!(in >> modulus >> count)) throw std::invalid_argument("invalid command header");
                auto roots = read_vector(in, count);
                Work work;
                vector_json(product_polynomial(roots, modulus, &work), work);
            } else if (mode == 'E') {
                Z modulus, beta;
                std::size_t steps, count;
                if (!(in >> modulus >> beta >> steps >> count)) throw std::invalid_argument("invalid command header");
                auto coefficients = read_vector(in, count);
                Work work;
                vector_json(geometric_evaluate(coefficients, beta, steps, modulus, &work), work);
            } else if (mode == 'L') {
                Z n, a, b, c;
                if (!(in >> n >> a >> b >> c)) throw std::invalid_argument("invalid command header");
                const auto value = line_factor(n, a, b, c);
                std::cout << "{\"factor\":";
                if (value) std::cout << *value; else std::cout << "null";
                std::cout << "}";
            } else throw std::invalid_argument("unknown command");
            std::cout << "\n";
        } catch (const std::exception& exc) {
            std::cout << "{\"error\":\"" << exc.what() << "\"}\n";
        }
    }
}
