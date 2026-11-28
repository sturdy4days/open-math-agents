// Enumerate symmetric five-AP-free cores and their possible singleton pairs.
// GCC or Clang, C++17. Coordinates run from -halfLength to +halfLength.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <string_view>
#include <vector>

using Mask = std::uint64_t;
using Sites = __uint128_t;
constexpr int maxHalfLength = 58;
int halfLength, center, requiredPairs, target, bestExtra = -1;
bool maximize = false;
Sites bestWitness = 0;
std::vector<Mask> edges;
std::vector<Mask> obstructions[maxHalfLength];
std::array<std::uint64_t,maxHalfLength+1> histogram{};
std::uint64_t nodes = 0, cores = 0, solutions = 0;

Mask bit(int x) { return Mask(1) << x; }
Sites site(int x) { return Sites(1) << (x + halfLength); }
int count(Mask x) { return __builtin_popcountll(x); }

std::vector<Mask> minimalEdges(std::vector<Mask> candidates) {
    std::sort(candidates.begin(), candidates.end(), [](Mask x, Mask y) {
        return count(x) == count(y) ? x < y : count(x) < count(y);
    });
    std::vector<Mask> minimal;
    for (Mask x : candidates) {
        if (std::none_of(minimal.begin(), minimal.end(), [x](Mask y) { return (x & y) == y; }))
            minimal.push_back(x);
    }
    return minimal;
}

void buildEdges() {
    std::vector<Mask> candidates;
    for (int d = 1; 4*d <= 2*halfLength; ++d) {
        for (int a = -halfLength; a + 4*d <= halfLength; ++a) {
            Mask folded = 0;
            std::array<int,5> points{};
            bool allowed = true;
            for (int j = 0; j < 5; ++j) {
                points[j] = a + j*d;
                int r = std::abs(points[j]);
                if (r) folded |= bit(r-1);
                else if (!center) allowed = false;
            }
            if (!allowed) continue;
            candidates.push_back(folded);
            for (int x : points) {
                if (x <= 0 || std::find(points.begin(),points.end(),-x) != points.end()) continue;
                obstructions[x-1].push_back(folded ^ bit(x-1));
            }
        }
    }
    edges = minimalEdges(std::move(candidates));
    for (int i = 0; i < halfLength; ++i)
        obstructions[i] = minimalEdges(std::move(obstructions[i]));
}

bool progressionFree(Sites s) {
    for (int d = 1; 4*d <= 2*halfLength; ++d)
        if (s & (s >> d) & (s >> (2*d)) & (s >> (3*d)) & (s >> (4*d))) return false;
    return true;
}

void orientations(Sites s, const std::vector<int>& eligible, int start, int need) {
    if (!need) {
        ++solutions;
        std::cout << "Witness " << std::uint64_t(s >> 64) << " " << std::uint64_t(s) << "\n";
        return;
    }
    for (int j = start; j + need <= int(eligible.size()); ++j)
        for (int x : {eligible[j], -eligible[j]}) {
            Sites next = s | site(x);
            if (progressionFree(next)) orientations(next, eligible, j+1, need-1);
        }
}

bool extension(Sites s, const std::vector<int>& eligible, int start, int need) {
    if (!need) { bestWitness = s; return true; }
    for (int j = start; j + need <= int(eligible.size()); ++j)
        for (int x : {eligible[j], -eligible[j]}) {
            Sites next = s | site(x);
            if (progressionFree(next) && extension(next, eligible, j+1, need-1)) return true;
        }
    return false;
}

void inspect(Mask core) {
    ++cores;
    Sites physical = center ? site(0) : 0;
    std::vector<int> eligible;
    for (int x = 1; x <= halfLength; ++x) {
        if (core & bit(x-1)) {
            physical |= site(x) | site(-x);
            continue;
        }
        const auto& blocked = obstructions[x-1];
        if (std::none_of(blocked.begin(), blocked.end(), [core](Mask e) {return (e & core) == e;}))
            eligible.push_back(x);
    }
    if (!progressionFree(physical)) std::abort();
    ++histogram[eligible.size()];
    if (maximize) {
        for (int size = int(eligible.size()); size > bestExtra; --size) {
            if (extension(physical,eligible,0,size)) {
                bestExtra = size;
                break;
            }
        }
        return;
    }
    int singles = target-center-2*requiredPairs;
    if (singles >= 0 && singles <= int(eligible.size()))
        orientations(physical, eligible, 0, singles);
}

void chooseRemaining(Mask chosen, Mask available, int need) {
    if (!need) { inspect(chosen); return; }
    while (count(available) >= need) {
        Mask one = available & -available;
        available ^= one;
        chooseRemaining(chosen | one, available, need-1);
    }
}

void enumerate(Mask chosen, Mask dropped) {
    ++nodes;
    if (count(chosen) > requiredPairs) return;
    for (Mask edge : edges) {
        if (edge & dropped) continue;
        Mask rest = edge & ~chosen;
        if (!rest) return;
        if (!(rest & (rest-1))) dropped |= rest;
    }
    int budget = halfLength-requiredPairs-count(dropped);
    if (budget < 0) return;

    std::array<int,maxHalfLength> priorities{};
    std::array<std::vector<Mask>,6> byWidth;
    for (Mask edge : edges) {
        if (edge & dropped) continue;
        Mask rest = edge & ~chosen;
        int width = count(rest);
        byWidth[width].push_back(rest);
        for (Mask positions=rest; positions; positions &= positions-1)
            priorities[__builtin_ctzll(positions)] += 1 << (2*(5-width));
    }
    Mask used = 0;
    for (int width = 2; width <= 5; ++width)
        for (Mask rest : byWidth[width]) {
            if (rest & used) continue;
            used |= rest;
            if (--budget < 0) return;
        }

    int pivot = std::max_element(priorities.begin(), priorities.begin()+halfLength)-priorities.begin();
    if (!priorities[pivot]) {
        Mask undecided = (bit(halfLength)-1) & ~(chosen | dropped);
        chooseRemaining(chosen, undecided, requiredPairs-count(chosen));
        return;
    }
    enumerate(chosen | bit(pivot), dropped);
    enumerate(chosen, dropped | bit(pivot));
}

bool parse(std::string_view s, int& x) {
    auto [end, error] = std::from_chars(s.data(), s.data()+s.size(), x);
    return error == std::errc{} && end == s.data()+s.size();
}
int main(int argc, char** argv) {
    if (argc != 5) return 2;
    maximize = std::string_view(argv[4]) == "max";
    if (!parse(argv[1],halfLength) || !parse(argv[2],center) ||
        !parse(argv[3],requiredPairs) || (!maximize && !parse(argv[4],target)) ||
        halfLength < 1 || halfLength > maxHalfLength || (center != 0 && center != 1) ||
        requiredPairs < 0 || requiredPairs > halfLength || target < 0 || target > 2*halfLength+1) return 2;
    buildEdges();
    enumerate(0,0);
    std::cout << "cores " << cores << " solutions " << solutions << " nodes " << nodes << "\n";
    if (maximize && cores) {
        std::cout << "maximum " << center+2*requiredPairs+bestExtra << " witness "
                  << std::uint64_t(bestWitness >> 64) << " " << std::uint64_t(bestWitness) << "\n";
    }
    for (int i = 0; i <= halfLength; ++i)
        if (histogram[i]) std::cout << "eligible " << i << " : " << histogram[i] << "\n";
}
