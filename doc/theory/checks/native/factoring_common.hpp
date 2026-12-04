#pragma once
// Exact shared arithmetic for the research port. No floating-point geometry.
#include <gmpxx.h>
#include <array>
#include <cstdint>
#include <limits>
#include <map>
#include <optional>
#include <stdexcept>
#include <string>
#include <vector>

namespace zf {
using Z = mpz_class;
using Q = mpq_class;
using Row = std::array<Z, 4>;
using Work = std::map<std::string, std::uint64_t>;
inline Z floor_div(const Z& a, const Z& b) {
    if (b == 0) throw std::invalid_argument("division by zero");
    Z out; mpz_fdiv_q(out.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t()); return out;
}
inline Z mod(const Z& a, const Z& b) {
    if (b <= 0) throw std::invalid_argument("nonpositive modulus");
    Z out; mpz_mod(out.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t()); return out;
}
inline std::uint64_t bit_length(const Z& a) {
    return a == 0 ? 0 : static_cast<std::uint64_t>(mpz_sizeinbase(a.get_mpz_t(), 2));
}
inline Z gcdz(const Z& a, const Z& b) {
    Z out; mpz_gcd(out.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t()); return out;
}
inline Z isqrtz(const Z& a) {
    if (a < 0) throw std::invalid_argument("negative integer square root");
    Z out; mpz_sqrt(out.get_mpz_t(), a.get_mpz_t()); return out;
}
inline Z powmod(const Z& a, const Z& exponent, const Z& n) {
    if (n <= 1) throw std::invalid_argument("invalid modular power modulus");
    Z base = mod(a, n), power = exponent, out;
    if (power < 0) {
        if (!mpz_invert(base.get_mpz_t(), base.get_mpz_t(), n.get_mpz_t()))
            throw std::invalid_argument("modular inverse does not exist");
        power = -power;
    }
    mpz_powm(out.get_mpz_t(), base.get_mpz_t(), power.get_mpz_t(), n.get_mpz_t());
    return out;
}
inline std::size_t checked_size(const Z& a) {
    static_assert(sizeof(unsigned long) == sizeof(std::size_t), "64-bit Unix ABI required");
    if (a < 0 || !mpz_fits_ulong_p(a.get_mpz_t()))
        throw std::overflow_error("count does not fit native size");
    return static_cast<std::size_t>(a.get_ui());
}
}
