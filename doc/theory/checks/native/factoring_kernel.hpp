#pragma once
// Exact arithmetic port of factoring_global_batching.batch_layer_union and
// factoring_layer_bsgs polynomial primitives. The search order and logical work
// counters intentionally match Python, including zero-valued Counter entries.
#include "factoring_common.hpp"
#include <algorithm>
#include <cstddef>
#include <utility>

namespace zf {

struct KernelResult {
    std::string status;
    std::optional<Z> factor;
    std::optional<std::string> reason;
    Work work;
};

namespace kernel_detail {
// This research ABI admits N < 2^64 and explicit unions with at most 2^40
// layers. A separate 1-GiB limit on each explicit native array/buffer fails
// closed on hostile allocations; complete 64-bit dyadic searches are far
// smaller (total < 2^32, fewer than 96 split rows). No search is truncated.
constexpr std::uint64_t max_layers = std::uint64_t(1) << 40;
constexpr std::size_t max_buffer_bytes = std::size_t(1) << 30;

inline Z integer_size(std::size_t value) {
    static_assert(sizeof(unsigned long) == 8 && sizeof(std::size_t) == 8,
                  "64-bit Unix ABI required");
    return Z(static_cast<unsigned long>(value));
}

inline std::uint64_t count_size(std::size_t value) {
    static_assert(sizeof(std::size_t) <= sizeof(std::uint64_t),
                  "size_t exceeds counter range");
    return static_cast<std::uint64_t>(value);
}

inline std::size_t added_size(std::size_t first, std::size_t second) {
    if (second > std::numeric_limits<std::size_t>::max() - first)
        throw std::overflow_error("native size addition overflow");
    return first + second;
}

inline std::size_t buffer_size(std::size_t count, std::size_t width) {
    if (width && count > max_buffer_bytes / width)
        throw std::length_error("native kernel buffer exceeds 1 GiB");
    return count * width;
}

template <class T> inline void check_vector(std::size_t count) {
    buffer_size(count, sizeof(T));
    if (count > std::vector<T>().max_size())
        throw std::length_error("native vector is too large");
}

inline void add_work(Work& work, const std::string& key, std::uint64_t amount) {
    auto& value = work[key];
    if (amount > std::numeric_limits<std::uint64_t>::max() - value)
        throw std::overflow_error("native logical work counter overflow");
    value += amount;
}

inline void valid_modulus(const Z& modulus) {
    if (modulus < 3 || bit_length(modulus) > 64)
        throw std::invalid_argument("native kernel modulus outside [3,2^64)");
}

inline void valid_coefficients(const std::vector<Z>& coefficients,
                               const Z& modulus) {
    check_vector<Z>(coefficients.size());
    for (const auto& coefficient : coefficients)
        if (coefficient < 0 || coefficient >= modulus)
            throw std::invalid_argument("noncanonical polynomial coefficient");
}

// Little-endian byte slots exactly reproduce Python int.from_bytes(...,
// "little"). GMP exports zero as zero bytes, so buffers are zero-filled.
inline Z pack_coefficients(const std::vector<Z>& coefficients,
                           std::size_t byte_width) {
    std::vector<unsigned char> bytes(buffer_size(coefficients.size(), byte_width), 0);
    for (std::size_t i = 0; i < coefficients.size(); ++i) {
        if (bit_length(coefficients[i]) > byte_width * 8)
            throw std::overflow_error("coefficient exceeds its byte slot");
        std::size_t written = 0;
        mpz_export(bytes.data() + i * byte_width, &written, -1, 1, 0, 0,
                   coefficients[i].get_mpz_t());
        if (written > byte_width)
            throw std::logic_error("GMP coefficient export overflow");
    }
    Z packed;
    mpz_import(packed.get_mpz_t(), bytes.size(), -1, 1, 0, 0, bytes.data());
    return packed;
}
}  // namespace kernel_detail

inline std::vector<Z> polynomial_multiply(const std::vector<Z>& first,
                                           const std::vector<Z>& second,
                                           const Z& modulus,
                                           Work* measured = nullptr) {
    using namespace kernel_detail;
    valid_modulus(modulus);
    valid_coefficients(first, modulus);
    valid_coefficients(second, modulus);
    Work unused;
    Work& work = measured ? *measured : unused;
    if (first.empty() || second.empty()) return {};
    const auto input_count = added_size(first.size(), second.size());
    const auto output_count = input_count - 1;
    check_vector<Z>(output_count);
    const Z coefficient_bound = integer_size(std::min(first.size(), second.size()))
                                * (modulus - 1) * (modulus - 1);
    const auto byte_width = static_cast<std::size_t>((bit_length(coefficient_bound) + 7) / 8);
    const auto output_bytes = buffer_size(output_count, byte_width);
    const Z packed_first = pack_coefficients(first, byte_width);
    const Z packed_second = pack_coefficients(second, byte_width);
    const Z packed_result = packed_first * packed_second;
    add_work(work, "polynomial_products", 1);
    add_work(work, "coefficient_visits", count_size(added_size(input_count, output_count)));
    add_work(work, "packed_input_bits_total", bit_length(packed_first) + bit_length(packed_second));
    add_work(work, "packed_output_bits_total", bit_length(packed_result));
    work["maximum_packed_bits"] = std::max({work["maximum_packed_bits"],
        bit_length(packed_first), bit_length(packed_second), bit_length(packed_result)});
    work["maximum_polynomial_degree"] = std::max(work["maximum_polynomial_degree"],
                                                count_size(output_count - 1));
    if (bit_length(packed_result) > output_bytes * 8)
        throw std::logic_error("Kronecker coefficient carry escaped its output buffer");
    std::vector<unsigned char> bytes(output_bytes, 0);
    std::size_t written = 0;
    mpz_export(bytes.data(), &written, -1, 1, 0, 0, packed_result.get_mpz_t());
    if (written > output_bytes) throw std::logic_error("GMP product export overflow");
    std::vector<Z> result(output_count);
    for (std::size_t i = 0; i < output_count; ++i) {
        mpz_import(result[i].get_mpz_t(), byte_width, -1, 1, 0, 0,
                   bytes.data() + i * byte_width);
        mpz_mod(result[i].get_mpz_t(), result[i].get_mpz_t(), modulus.get_mpz_t());
    }
    return result;
}

inline std::vector<Z> product_polynomial(const std::vector<Z>& roots,
                                         const Z& modulus,
                                         Work* measured = nullptr) {
    using namespace kernel_detail;
    valid_modulus(modulus);
    check_vector<std::vector<Z>>(roots.size());
    Work unused;
    Work& work = measured ? *measured : unused;
    std::vector<std::vector<Z>> level;
    level.reserve(roots.size());
    for (const auto& root : roots) level.push_back({mod(-root, modulus), Z(1)});
    if (level.empty()) return {Z(1)};
    while (level.size() > 1) {
        std::vector<std::vector<Z>> next;
        next.reserve((level.size() + 1) / 2);
        for (std::size_t i = 0; i < level.size(); i += 2) {
            if (i + 1 < level.size())
                next.push_back(polynomial_multiply(level[i], level[i + 1], modulus, &work));
            else
                next.push_back(std::move(level[i]));
        }
        level = std::move(next);
    }
    return std::move(level[0]);
}

inline std::vector<Z> geometric_evaluate(const std::vector<Z>& coefficients,
                                         const Z& beta,
                                         std::size_t steps,
                                         const Z& modulus,
                                         Work* measured = nullptr) {
    using namespace kernel_detail;
    valid_modulus(modulus);
    if (beta < 0 || beta >= modulus || gcdz(beta, modulus) != 1 || coefficients.empty())
        throw std::invalid_argument("invalid geometric evaluation input");
    valid_coefficients(coefficients, modulus);
    check_vector<Z>(steps);
    Work unused;
    Work& work = measured ? *measured : unused;
    if (!steps) return {};
    const auto degree = coefficients.size() - 1;
    const auto chirp_count = added_size(degree, steps);
    check_vector<Z>(chirp_count);
    std::vector<Z> weighted;
    weighted.reserve(coefficients.size());
    Z weight = 1, ratio = beta;
    for (const auto& coefficient : coefficients) {
        weighted.push_back(mod(coefficient * weight, modulus));
        weight = mod(weight * ratio, modulus);
        ratio = mod(ratio * beta, modulus);
    }
    const Z degree_z = integer_size(degree);
    const Z triangular_exponent = -(degree_z * (degree_z + 1)) / 2;
    const Z inverse = powmod(beta, Z(-1), modulus);
    weight = powmod(beta, triangular_exponent, modulus);
    ratio = powmod(beta, degree_z, modulus);
    add_work(work, "modular_power_calls", 3);
    add_work(work, "power_exponent_bits", 1 + bit_length(triangular_exponent) + bit_length(degree_z));
    std::vector<Z> chirp;
    chirp.reserve(chirp_count);
    for (std::size_t i = 0; i < chirp_count; ++i) {
        chirp.push_back(weight);
        weight = mod(weight * ratio, modulus);
        ratio = mod(ratio * inverse, modulus);
    }
    const auto convolution = polynomial_multiply(weighted, chirp, modulus, &work);
    std::vector<Z> values;
    values.reserve(steps);
    weight = 1;
    ratio = 1;
    for (std::size_t index = 0; index < steps; ++index) {
        values.push_back(mod(weight * convolution[degree + index], modulus));
        weight = mod(weight * ratio, modulus);
        ratio = mod(ratio * beta, modulus);
    }
    add_work(work, "modular_multiplications", 3 * count_size(coefficients.size())
             + 2 * count_size(chirp_count) + 3 * count_size(steps));
    return values;
}

inline std::optional<Z> line_factor(const Z& n, const Z& a, const Z& b,
                                   const Z& c) {
    if (a == 0 && b == 0) throw std::invalid_argument("zero physical line normal");
    if (a == 0 || b == 0) {
        const Z& divisor = a == 0 ? b : a;
        const Z value = c % divisor == 0 ? Z(c / divisor) : Z(0);
        if (value > 1 && value < n && n % value == 0) return value;
        return std::nullopt;
    }
    const Z discriminant = c * c - 4 * a * b * n;
    if (discriminant < 0) return std::nullopt;
    const Z root = isqrtz(discriminant);
    if (root * root != discriminant) return std::nullopt;
    const Z denominator = 2 * a;
    for (const Z& numerator : std::array<Z, 2>{Z(c - root), Z(c + root)}) {
        if (numerator % denominator == 0) {
            const Z value = numerator / denominator;
            if (value > 1 && value < n && n % value == 0
                    && a * value + b * (n / value) == c)
                return value;
        }
    }
    return std::nullopt;
}

inline KernelResult batch(const Z& n, const std::vector<Row>& rows,
                           std::uint64_t step = 12, const Z& alpha = Z(2)) {
    using namespace kernel_detail;
    valid_modulus(n);
    if (!step || alpha < 0 || alpha >= n)
        throw std::invalid_argument("invalid union input");
    check_vector<Row>(rows.size());
    Z total_z = 0;
    for (const auto& row : rows) {
        if ((row[0] == 0 && row[1] == 0) || row[3] < 0)
            throw std::invalid_argument("invalid layer coefficients or count");
        total_z += row[3];
        if (total_z > integer_size(max_layers))
            throw std::length_error("native union layer total exceeds 2^40");
    }
    const auto total = checked_size(total_z);
    Work work;
    work["layer_total"] = count_size(total);
    work["layer_groups"] = count_size(rows.size());
    auto done = [&](std::string status, std::optional<Z> factor = std::nullopt,
                    std::optional<std::string> reason = std::nullopt) {
        return KernelResult{std::move(status), std::move(factor), std::move(reason), work};
    };
    if (!total) return done("no_prime_factor");
    const auto size = checked_size(isqrtz(total_z - 1) + 1);
    check_vector<Z>(size);
    work["baby_length"] = count_size(size);
    Z divisor = gcdz(alpha, n);
    add_work(work, "gcds", 1);
    if (divisor > 1 && divisor < n) return done("factor", divisor);
    if (divisor == n) return done("unresolved", std::nullopt, "base");
    const Z step_z = integer_size(static_cast<std::size_t>(step));
    const Z beta = powmod(alpha, step_z, n);
    add_work(work, "modular_power_calls", 1);
    add_work(work, "power_exponent_bits", bit_length(step_z));
    std::vector<Z> babies;
    babies.reserve(size);
    babies.push_back(Z(1));
    for (std::size_t index = 1; index < size; ++index) {
        babies.push_back(mod(babies.back() * beta, n));
        add_work(work, "modular_multiplications", 1);
        divisor = gcdz(babies.back() - 1, n);
        add_work(work, "gcds", 1);
        if (divisor > 1 && divisor < n) return done("factor", divisor);
        if (divisor == n) return done("unresolved", std::nullopt, "order");
    }
    check_vector<std::pair<Z, std::size_t>>(babies.size());
    std::vector<std::pair<Z, std::size_t>> lookup;
    lookup.reserve(babies.size());
    for (std::size_t index = 0; index < babies.size(); ++index)
        lookup.emplace_back(babies[index], index);
    std::sort(lookup.begin(), lookup.end());
    const Z advance = powmod(beta, -integer_size(size), n);
    add_work(work, "modular_power_calls", 1);
    add_work(work, "power_exponent_bits", bit_length(integer_size(size)));
    std::size_t giant_bound = 0;
    for (const auto& row : rows) {
        const auto count = checked_size(row[3]);
        if (count) giant_bound = added_size(giant_bound, 1 + (count - 1) / size);
    }
    check_vector<Z>(giant_bound);
    std::vector<Z> giants;
    giants.reserve(giant_bound);
    for (const auto& row : rows) {
        const Z& a = row[0];
        const Z& b = row[1];
        const Z& c0 = row[2];
        const auto count = checked_size(row[3]);
        if (!count) continue;
        const Z exponent = a + b * n - c0;
        Z target = powmod(alpha, exponent, n);
        add_work(work, "modular_power_calls", 1);
        add_work(work, "power_exponent_bits", bit_length(exponent));
        for (std::size_t offset = 0; offset < count; offset += size) {
            add_work(work, "giant_steps", 1);
            const auto found = std::lower_bound(lookup.begin(), lookup.end(),
                                               std::make_pair(target, std::size_t(0)));
            if (found == lookup.end() || found->first != target) {
                giants.push_back(target);
            } else {
                add_work(work, "exact_collisions", 1);
                const auto index = offset + found->second;
                if (index < count) {
                    add_work(work, "line_checks", 1);
                    const auto factor = line_factor(n, a, b, c0 + step_z * integer_size(index));
                    if (factor) return done("factor", factor, "exact_line");
                } else {
                    add_work(work, "padding_collisions", 1);
                }
            }
            target = mod(target * advance, n);
            add_work(work, "modular_multiplications", 1);
        }
    }
    work["retained_giants"] = count_size(giants.size());
    const auto polynomial = product_polynomial(giants, n, &work);
    const auto values = geometric_evaluate(polynomial, beta, size, n, &work);
    for (std::size_t index = 0; index < babies.size(); ++index) {
        divisor = gcdz(values[index], n);
        add_work(work, "gcds", 1);
        if (divisor > 1 && divisor < n) return done("factor", divisor, "polynomial_gcd");
        if (divisor == n) {
            add_work(work, "collision_localizations", 1);
            for (const auto& giant : giants) {
                divisor = gcdz(babies[index] - giant, n);
                add_work(work, "gcds", 1);
                if (divisor > 1 && divisor < n) return done("factor", divisor, "localized_gcd");
            }
            throw std::runtime_error("nonzero global differences failed to localize a zero product");
        }
    }
    return done("no_prime_factor");
}
}  // namespace zf
