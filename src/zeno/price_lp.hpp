#pragma once
// The pieces of the linear program of the prices shared by the clique (price_program.cpp) and the
// flight graphs (graph_solve.cpp): the oracles of the cheapest walk and route, and a revised
// simplex with a dense inverse of the basis. Private to the library.

#include <zeno/types.hpp>

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <utility>
#include <vector>

namespace zeno::detail::lp
{
inline constexpr double kInf = std::numeric_limits<double>::infinity();
inline constexpr double kTie = 1e-12;     // two walks or routes this close have the same weight
inline constexpr double kReduced = 1e-7;  // a walk or a route enters below this reduced cost
inline constexpr double kBox = 1e-9;      // a price leaves [0, cap] beyond this
inline constexpr double kPivot = 1e-9;    // least pivot of the ratio test
inline constexpr double kSingular = 1e-11; // least pivot of a factorisation
inline constexpr double kInteger = 1e-6;  // q mu is an integer within this
inline constexpr int kRefactor = 256;     // pivots between two factorisations of the basis
inline constexpr std::int64_t kSmallDenominator = 12; // a proof with a denominator up to this one is returned at once

inline std::size_t idx(std::int64_t v) { return static_cast<std::size_t>(v); }

/// A flight a -> b of Network.triLower, a != b.
struct Arc
{
    int from = 0, to = 0;
    Time duration = 0; ///< in units of the gcd of the hub durations
    double land = 0;   ///< landing cost at `to`, 0 without a target
    double cap = kInf; ///< largest price: `land` for a flight of duration 0
};

/// The two oracles: the cheapest walk of a plane and the cheapest route of a passenger.
class Oracles
{
public:
    Oracles(std::vector<Arc> arcs, int locations, Time steps)
        : arcs_(std::move(arcs)), L_(locations), goal_(locations - 1), steps_(steps), V_((idx(steps) + 1) * idx(locations)),
          predArc_(V_.size()), predTime_(V_.size()), rho_(idx(locations)), rhoPred_(idx(locations))
    {
    }

    [[nodiscard]] const std::vector<Arc>& arcs() const noexcept { return arcs_; }
    /// Flight relaxations of one call of walk() and one of route().
    [[nodiscard]] std::uint64_t work() const noexcept { return (static_cast<std::uint64_t>(steps_) + 1 + static_cast<std::uint64_t>(L_)) * arcs_.size(); }

    /// The least weight of a walk from C_I at time 0 to C_G by the level, for
    /// the weights w of the flights (no cycle of duration 0 may be negative),
    /// and in `count` how often an argmin walk flies each flight. kInf, and
    /// `count` zero, if no walk reaches C_G.
    double walk(const std::vector<double>& w, std::vector<int>& count)
    {
        const std::size_t A = arcs_.size();
        for(Time tau = 0; tau <= steps_; ++tau)
        {
            for(int x = 0; x < L_; ++x)
            {
                const std::size_t i = cell(tau, x);
                if(tau == 0)
                {
                    V_[i] = x == 0 ? 0.0 : kInf;
                    predArc_[i] = kStart;
                }
                else
                {
                    V_[i] = V_[cell(tau - 1, x)];
                    predArc_[i] = kWait;
                    predTime_[i] = tau - 1;
                }
            }
            for(std::size_t k = 0; k < A; ++k)
                if(arcs_[k].duration > 0 && arcs_[k].duration <= tau)
                    relax(k, tau - arcs_[k].duration, tau, w[k]);
            for(int round = 0; round < L_; ++round)
            {
                bool changed = false;
                for(std::size_t k = 0; k < A; ++k)
                    if(arcs_[k].duration == 0)
                        changed = relax(k, tau, tau, w[k]) || changed;
                if(!changed)
                    break;
            }
        }
        std::ranges::fill(count, 0);
        const double value = V_[cell(steps_, goal_)];
        if(value == kInf)
            return kInf;
        Time tau = steps_;
        for(int x = goal_; predArc_[cell(tau, x)] != kStart;)
        {
            const std::size_t i = cell(tau, x);
            if(const int k = predArc_[i]; k >= 0)
            {
                ++count[idx(k)];
                x = arcs_[idx(k)].from;
            }
            tau = predTime_[i];
        }
        return value;
    }

    /// The least price of a route from C_I to C_G for the prices mu >= 0, and
    /// in `use` the flights of an argmin route (0 or 1 each).
    double route(const std::vector<double>& mu, std::vector<int>& use)
    {
        std::ranges::fill(rho_, kInf);
        std::ranges::fill(rhoPred_, -1);
        rho_[0] = 0.0;
        for(int round = 0; round < L_; ++round)
        {
            bool changed = false;
            for(std::size_t k = 0; k < arcs_.size(); ++k)
                if(rho_[idx(arcs_[k].from)] + mu[k] < rho_[idx(arcs_[k].to)] - kTie)
                {
                    rho_[idx(arcs_[k].to)] = rho_[idx(arcs_[k].from)] + mu[k];
                    rhoPred_[idx(arcs_[k].to)] = static_cast<int>(k);
                    changed = true;
                }
            if(!changed)
                break;
        }
        std::ranges::fill(use, 0);
        // At most L - 1 flights: a cycle of price 0 cannot be a shortest route's tail twice.
        int x = goal_;
        for(int hops = 0; hops < L_ && rhoPred_[idx(x)] >= 0; ++hops)
        {
            use[idx(rhoPred_[idx(x)])] = 1;
            x = arcs_[idx(rhoPred_[idx(x)])].from;
        }
        return rho_[idx(goal_)];
    }

private:
    static inline constexpr int kStart = -2, kWait = -1;
    [[nodiscard]] std::size_t cell(Time tau, int x) const noexcept { return idx(tau) * idx(L_) + idx(x); }
    bool relax(std::size_t k, Time from, Time to, double weight)
    {
        const double candidate = V_[cell(from, arcs_[k].from)] + weight;
        const std::size_t i = cell(to, arcs_[k].to);
        if(candidate < V_[i] - kTie)
        {
            V_[i] = candidate;
            predArc_[i] = static_cast<int>(k);
            predTime_[i] = from;
            return true;
        }
        return false;
    }

    std::vector<Arc> arcs_;
    int L_, goal_;
    Time steps_;
    std::vector<double> V_;
    std::vector<int> predArc_;
    std::vector<Time> predTime_;
    std::vector<double> rho_;
    std::vector<int> rhoPred_;
};

/// The basis of the revised simplex: its columns, their costs, the dense
/// inverse and the values of the basic variables.
class Basis
{
public:
    enum class Kind : std::uint8_t { Walk, Route, LeftBehind, Slack, Relief, Cycle, BoxSlack, Artificial };

    Basis(std::size_t rows, std::vector<double> rhs)
        : m_(rows), rhs_(std::move(rhs)), columns_(rows * rows, 0.0), cost_(rows, 0.0), kind_(rows, Kind::Slack), inverse_(rows * rows, 0.0), x_(rows, 0.0)
    {
    }

    [[nodiscard]] std::size_t rows() const noexcept { return m_; }
    /// The column, the kind and the value of the basic variable of a slot.
    [[nodiscard]] const double* columnAt(std::size_t slot) const noexcept { return columns_.data() + slot * m_; }
    [[nodiscard]] Kind kindAt(std::size_t slot) const noexcept { return kind_[slot]; }
    [[nodiscard]] double valueAt(std::size_t slot) const noexcept { return x_[slot]; }
    void set(std::size_t slot, const std::vector<double>& column, double cost, Kind kind)
    {
        std::copy(column.begin(), column.end(), columns_.begin() + static_cast<std::ptrdiff_t>(slot * m_));
        cost_[slot] = cost;
        kind_[slot] = kind;
    }
    void setCost(Kind kind, double cost)
    {
        for(std::size_t i = 0; i < m_; ++i)
            if(kind_[i] == kind)
                cost_[i] = cost;
    }
    /// The value of the basic variable of a kind that has one column (LeftBehind), 0 if it is not basic.
    [[nodiscard]] double valueOf(Kind kind) const
    {
        for(std::size_t i = 0; i < m_; ++i)
            if(kind_[i] == kind)
                return x_[i];
        return 0.0;
    }

    /// Inverts the basis again from its columns (Gauss-Jordan with partial
    /// pivoting) and recomputes the basic values. False if it is singular.
    bool factor()
    {
        std::vector<double> matrix(m_ * m_);
        for(std::size_t slot = 0; slot < m_; ++slot)
            for(std::size_t r = 0; r < m_; ++r)
                matrix[r * m_ + slot] = columns_[slot * m_ + r];
        std::ranges::fill(inverse_, 0.0);
        for(std::size_t i = 0; i < m_; ++i)
            inverse_[i * m_ + i] = 1.0;
        for(std::size_t c = 0; c < m_; ++c)
        {
            std::size_t pivot = c;
            for(std::size_t r = c + 1; r < m_; ++r)
                if(std::abs(matrix[r * m_ + c]) > std::abs(matrix[pivot * m_ + c]))
                    pivot = r;
            if(std::abs(matrix[pivot * m_ + c]) < kSingular)
                return false;
            if(pivot != c)
                for(std::size_t k = 0; k < m_; ++k)
                {
                    std::swap(matrix[pivot * m_ + k], matrix[c * m_ + k]);
                    std::swap(inverse_[pivot * m_ + k], inverse_[c * m_ + k]);
                }
            const double scale = 1.0 / matrix[c * m_ + c];
            for(std::size_t k = 0; k < m_; ++k)
            {
                matrix[c * m_ + k] *= scale;
                inverse_[c * m_ + k] *= scale;
            }
            for(std::size_t r = 0; r < m_; ++r)
                if(r != c && matrix[r * m_ + c] != 0.0)
                {
                    const double f = matrix[r * m_ + c];
                    for(std::size_t k = 0; k < m_; ++k)
                    {
                        matrix[r * m_ + k] -= f * matrix[c * m_ + k];
                        inverse_[r * m_ + k] -= f * inverse_[c * m_ + k];
                    }
                }
        }
        for(std::size_t i = 0; i < m_; ++i)
        {
            double value = 0;
            for(std::size_t k = 0; k < m_; ++k)
                value += inverse_[i * m_ + k] * rhs_[k];
            x_[i] = value;
        }
        return true;
    }

    /// The dual values y = c_B B^-1.
    void duals(std::vector<double>& y) const
    {
        std::ranges::fill(y, 0.0);
        for(std::size_t i = 0; i < m_; ++i)
            if(cost_[i] != 0.0)
                for(std::size_t k = 0; k < m_; ++k)
                    y[k] += cost_[i] * inverse_[i * m_ + k];
    }

    /// Brings `column`, of reduced cost `reduced` for the duals y, into the
    /// basis by the ratio test, and updates the duals. False if no basic
    /// variable limits it (the program would be unbounded: not expected).
    bool enter(const std::vector<double>& column, double cost, Kind kind, double reduced, std::vector<double>& y, std::vector<double>& u)
    {
        for(std::size_t i = 0; i < m_; ++i)
        {
            double value = 0;
            for(std::size_t k = 0; k < m_; ++k)
                if(column[k] != 0.0)
                    value += inverse_[i * m_ + k] * column[k];
            u[i] = value;
        }
        std::size_t leave = m_;
        double ratio = kInf;
        for(std::size_t i = 0; i < m_; ++i)
            if(u[i] > kPivot)
            {
                const double r = std::max(x_[i], 0.0) / u[i];
                // The least ratio; among equal ones the largest pivot, for stability.
                if(r < ratio - 1e-13 || (r < ratio + 1e-13 && leave < m_ && u[i] > u[leave]))
                {
                    ratio = r;
                    leave = i;
                }
            }
        if(leave == m_)
            return false;
        const double pivot = u[leave];
        for(std::size_t k = 0; k < m_; ++k)
            inverse_[leave * m_ + k] /= pivot;
        for(std::size_t i = 0; i < m_; ++i)
            if(i != leave && u[i] != 0.0)
            {
                const double f = u[i];
                for(std::size_t k = 0; k < m_; ++k)
                    inverse_[i * m_ + k] -= f * inverse_[leave * m_ + k];
                x_[i] -= ratio * f;
            }
        x_[leave] = ratio;
        // The new duals price the entering column at 0 and leave the other basic columns at 0.
        for(std::size_t k = 0; k < m_; ++k)
            y[k] += reduced * inverse_[leave * m_ + k];
        set(leave, column, cost, kind);
        return true;
    }

private:
    std::size_t m_;
    std::vector<double> rhs_;
    std::vector<double> columns_; ///< column `slot` at [slot * m, slot * m + m)
    std::vector<double> cost_;
    std::vector<Kind> kind_;
    std::vector<double> inverse_; ///< row-major
    std::vector<double> x_;
};

} // namespace zeno::detail::lp
