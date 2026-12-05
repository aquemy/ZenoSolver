// Fuzz target: the certificate reader and the reference checker must never
// crash, hang or invoke undefined behaviour, whatever the input.
//
// Built with -fsanitize=fuzzer (ZS_BUILD_FUZZERS, clang) it is a libFuzzer
// target; built with ZS_FUZZ_REPLAY it is a program that feeds every file
// given on the command line (or found in the directories given) through the
// same entry point, which CTest runs on the seed corpus on every platform.
#include <zeno/certificate.hpp>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <sstream>
#include <stdexcept>
#include <string>

extern "C" int LLVMFuzzerTestOneInput(const std::uint8_t* data, std::size_t size)
{
    std::istringstream in(std::string(reinterpret_cast<const char*>(data), size));
    zeno::Certificate cert;
    try
    {
        cert = zeno::readCertificate(in);
    }
    catch(const std::runtime_error&)
    {
        return 0; // rejected input: fine
    }
    // Keep each run fast: the checker's cost grows with the instance.
    const auto& i = cert.instance;
    if(i.d.size() > 8 || i.t > 12 || i.p > 12 || cert.front.size() > 64)
        return 0;
    for(const auto* v : {&i.d, &i.dbar})
        for(auto x : *v)
            if(x > 10'000)
                return 0;
    for(const auto& point : cert.front)
        if(point.makespan > 1'000'000)
            return 0;
    // The price bound runs dynamic programs over the times 0..level: cap their total size.
    const auto locations = static_cast<std::uint64_t>(i.d.size()) + 2;
    std::uint64_t priceWork = 0;
    const auto add = [&](const zeno::PriceProof& proof) {
        priceWork += (static_cast<std::uint64_t>(std::max<zeno::Time>(proof.level, 0)) + 1) * locations * locations;
    };
    if(cert.fastest == zeno::GapBound::Price)
        add(cert.fastestPrice);
    for(std::size_t g = 0; g < cert.gaps.size() && g < cert.gapPrices.size(); ++g)
        if(cert.gaps[g] == zeno::GapBound::Price)
            add(cert.gapPrices[g]);
    // A tree of case splits runs one such program per leaf.
    const auto leaves = [](const auto& self, const zeno::SplitTree& node) -> std::uint64_t {
        if(node.leaf)
            return 1;
        std::uint64_t count = 0;
        for(const zeno::SplitTree& child : node.children)
            count += self(self, child);
        return count;
    };
    for(std::size_t g = 0; g < cert.gaps.size() && g < cert.gapSplits.size(); ++g)
        if(cert.gaps[g] == zeno::GapBound::Split)
            priceWork += (static_cast<std::uint64_t>(std::max<zeno::Time>(cert.gapSplits[g].level, 0)) + 1) * locations * locations *
                         leaves(leaves, cert.gapSplits[g].tree);
    if(priceWork > 20'000'000)
        return 0;
    try
    {
        (void)zeno::checkCertificate(cert);
    }
    catch(const std::invalid_argument&)
    {
        // Reported as an invalid instance by the library: fine.
    }
    return 0;
}

#ifdef ZS_FUZZ_REPLAY
#include <filesystem>
#include <fstream>
#include <iostream>
#include <iterator>
#include <vector>

int main(int argc, char** argv)
{
    std::size_t files = 0;
    const auto run = [&](const std::filesystem::path& path) {
        std::ifstream file(path, std::ios::binary);
        const std::vector<char> bytes{std::istreambuf_iterator<char>(file), std::istreambuf_iterator<char>()};
        LLVMFuzzerTestOneInput(reinterpret_cast<const std::uint8_t*>(bytes.data()), bytes.size());
        ++files;
    };
    for(int a = 1; a < argc; ++a)
    {
        const std::filesystem::path root(argv[a]);
        if(std::filesystem::is_directory(root))
        {
            for(const auto& entry : std::filesystem::recursive_directory_iterator(root))
                if(entry.is_regular_file())
                    run(entry.path());
        }
        else
            run(root);
    }
    std::cout << "fuzz-certificate replay: " << files << " inputs\n";
    return files > 0 ? 0 : 1;
}
#endif
