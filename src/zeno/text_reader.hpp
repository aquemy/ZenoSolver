#pragma once
// The tokenised reader shared by the certificate formats (certificate.cpp) and the formats of
// flight graphs (graph.cpp). Private to the library.

#include <zeno/flights.hpp>

#include <algorithm>
#include <cstdint>
#include <istream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace zeno::detail
{
/// Tokenised lines without comments or blank lines, with their numbers.
class Lines
{
public:
    explicit Lines(std::istream& in, std::string what = "certificate")
        : what_(std::move(what))
    {
        int number = 0;
        for(std::string line; std::getline(in, line);)
        {
            ++number;
            std::istringstream words(line);
            std::vector<std::string> tokens;
            for(std::string w; words >> w;)
                tokens.push_back(w);
            if(tokens.empty() || tokens.front().starts_with('#'))
                continue;
            lines_.push_back({number, std::move(tokens)});
        }
    }

    const std::vector<std::string>& next(const std::string& keyword, std::size_t arity)
    {
        if(pos_ >= lines_.size())
            throw std::runtime_error(what_ + ": unexpected end of file, expected '" + keyword + "'");
        const auto& [number, tokens] = lines_[pos_++];
        line_ = number;
        if(!keyword.empty() && tokens.front() != keyword)
            fail("expected '" + keyword + "', found '" + tokens.front() + "'");
        if(arity != kAny && tokens.size() != arity)
            fail("expected " + std::to_string(arity) + " tokens");
        return tokens;
    }

    [[noreturn]] void fail(const std::string& why) const
    {
        throw std::runtime_error(what_ + ", line " + std::to_string(line_) + ": " + why);
    }

    /// Whether the next line starts with `keyword`; nothing is consumed.
    [[nodiscard]] bool peek(const std::string& keyword) const
    {
        return pos_ < lines_.size() && lines_[pos_].second.front() == keyword;
    }

    std::int64_t number(const std::string& token) const
    {
        // Decimal digits only: std::stoll alone would also read a leading '+',
        // which the Lean reader (Parse.number) rejects.
        const bool digits = !token.empty() && std::ranges::all_of(token, [](char ch) { return ch >= '0' && ch <= '9'; });
        std::size_t used = 0;
        long long v = -1;
        try
        {
            if(digits)
                v = std::stoll(token, &used);
        }
        catch(const std::exception&)
        {
            used = 0;
        }
        if(!digits || used != token.size() || v < 0)
            fail("expected a non-negative integer, found '" + token + "'");
        if(v > kMaxValue)
            fail("value " + token + " exceeds the limit 2^36 of this reader");
        return v;
    }

    std::int64_t signedNumber(const std::string& token) const
    {
        if(!token.empty() && token.front() == '-')
            return -number(token.substr(1));
        return number(token);
    }

    bool done() const { return pos_ >= lines_.size(); }

    static constexpr std::size_t kAny = static_cast<std::size_t>(-1);
    /// Limits of this reader: they keep every sum of the checker far from
    /// overflow (at most 10^7 legs of values below 2^36).
    static constexpr std::int64_t kMaxValue = std::int64_t{1} << 36;
    static constexpr std::int64_t kMaxCount = 100'000;
    static constexpr std::int64_t kMaxLegs = 10'000'000;

private:
    std::string what_;
    std::vector<std::pair<int, std::vector<std::string>>> lines_;
    std::size_t pos_ = 0;
    int line_ = 0;
};

/// The pairs a price of a tree may name: those of a clique certificate (formats v1 and v2: a
/// pair of hubs is not a flight), or every pair of locations (format v3: the flights of a graph
/// may join the hubs, or a location to itself).
enum class PricePairs : std::uint8_t { NoHubPair, Any };

/// A tree of case splits from tokens[pos], as writeSplitTree writes it; `pos` ends after it.
/// Cities 1..n, locations 0..n+1.
[[nodiscard]] SplitTree readSplitTree(Lines& lines, const std::vector<std::string>& tokens, std::size_t& pos, std::int64_t n, int depth,
                                      PricePairs pairs = PricePairs::NoHubPair);

/// A tree of case splits as tokens, each preceded by a space (cities 1..n).
void writeSplitTree(std::ostream& out, const SplitTree& node);
} // namespace zeno::detail
