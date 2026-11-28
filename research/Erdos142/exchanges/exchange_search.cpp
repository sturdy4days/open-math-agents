// Independent search by adding sites and hitting the progressions they create.
// Build with g++ or clang++ -O3 -std=c++17. Bits 0,...,116 denote interval sites.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <string_view>

using Mask = __uint128_t;
struct Progression { Mask holes, old; };
constexpr int N = 117;
Mask original = 0;
int radius;
long long decisions, covers, successes;
std::vector<int> holes;
std::vector<Progression> bySite[N];
Mask bit(int x) { return Mask(1) << x; }
int count(Mask x) {
    return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x >> 64));
}

// Find and certify a lower bound on the deletions still needed for this list.
bool canHit(const std::vector<Mask>& edges, Mask deleted, Mask protectedOld,
            int budget, Mask& branch) {
    Mask used = 0;
    int disjointCount = 0, width = 6;
    branch = 0;
    for (Mask edge : edges) {
        if (edge & deleted) continue;
        Mask choices = edge & ~protectedOld;
        if (!choices) return false;
        int size = count(choices);
        if (size < width) { width = size; branch = choices; }
        if (!(used & choices)) {
            used |= choices;
            if (++disjointCount > budget) return false;
        }
    }
    return true;
}

void extend(Mask, Mask, Mask, const std::vector<int>&, int);

// Every unhit progression forces the removal of an old site. The branches
// partition the choices by the first removed site of that progression.
void cover(Mask added, Mask deleted, Mask keep, const std::vector<int>& later,
           int need, const std::vector<Mask>& edges) {
    ++covers;
    Mask branch;
    if (!canHit(edges, deleted, keep, radius - count(deleted), branch)) return;
    if (!branch) {
        if (need > 0) extend(added, deleted, keep, later, need);
        else {
            Mask result = (original & ~deleted) | added;
            if (count(result) < 69) std::abort();
            for (int s = 1; s <= 29; ++s)
                if (result & (result >> s) & (result >> (2*s)) & (result >> (3*s)) &
                    (result >> (4*s))) std::abort();
            ++successes;
            std::cout << "WITNESS " << (uint64_t)(result >> 64) << " "
                      << (uint64_t)result << std::endl;
        }
        return;
    }
    while (branch) {
        Mask v = branch & -branch;
        branch ^= v;
        cover(added, deleted | v, keep, later, need, edges);
        keep |= v;
    }
}

void extend(Mask added, Mask deleted, Mask keep, const std::vector<int>& available, int need) {
    ++decisions;
    std::vector<int> viable;
    std::vector<std::vector<Mask>> newEdges;
    for (int x : available) {
        Mask next = added | bit(x);
        std::vector<Mask> unmet;
        for (const auto& p : bySite[x])
            if (!(p.holes & ~next) && !(p.old & deleted)) unmet.push_back(p.old);
        Mask branch;
        if (canHit(unmet, deleted, keep, radius - count(deleted), branch)) {
            viable.push_back(x);
            newEdges.push_back(std::move(unmet));
        }
    }
    for (int i = 0; i + need <= (int)viable.size(); ++i) {
        std::vector<int> later(viable.begin()+i+1, viable.end());
        cover(added | bit(viable[i]), deleted, keep, later, need-1, newEdges[i]);
    }
}

bool readNumber(std::string_view s, int& number) {
    auto [last, ec] = std::from_chars(s.data(), s.data() + s.size(), number);
    return ec == std::errc{} && last == s.data() + s.size();
}

int main(int argc, char** argv) {
    int first, last, mode;
    if (argc != 4 || !readNumber(argv[1], first) || !readNumber(argv[2], last) ||
        !readNumber(argv[3], mode) || first < 0 || last < first || last > 48 ||
        (mode != 0 && mode != 1) || (mode && first < 2)) {
        std::cerr << "Usage: exchange_search FIRST LAST MODE (0=all, 1=three sparse additions)\n";
        return 2;
    }
    for (const char* c = "310849302114372954170374888707774710"; *c; ++c)
        original = original * 10 + (*c - '0');
    original >>= 1;
    for (int x = 0; x < N; ++x) if (!(original & bit(x))) holes.push_back(x);
    for (int d = 1; 4*d < N; ++d) for (int a = 0; a+4*d < N; ++a) {
        Mask p = 0;
        for (int i = 0; i < 5; ++i) p |= bit(a+i*d);
        auto e = Progression{p & ~original, p & original};
        if (!e.holes) std::abort();
        for (int x : holes) if (e.holes & bit(x)) bySite[x].push_back(e);
    }
    const bool sparse = mode == 1;
    for (radius = first; radius <= last; ++radius) {
        decisions = covers = successes = 0;
        if (!sparse) extend(0, 0, 0, holes, radius+1);
        else for (int i : holes) if (i%5 == 2)
            for (int j : holes) if (i < j && j%5 == 2)
                for (int k : holes) if (j < k && k%5 == 2) {
                    Mask triple = bit(i)|bit(j)|bit(k);
                    std::vector<Mask> edges;
                    std::vector<int> rest;
                    for (int x : holes) {
                        if (!(triple & bit(x))) {rest.push_back(x); continue;}
                        for (const auto& p : bySite[x])
                            if (!(p.holes & ~triple) && (p.holes & -p.holes) == bit(x))
                                edges.push_back(p.old);
                    }
                    cover(triple, 0, 0, rest, radius-2, edges);
                }
        std::cout << "radius " << radius << " extend " << decisions << " cover " << covers
                  << " witnesses " << successes << std::endl;
    }
}
