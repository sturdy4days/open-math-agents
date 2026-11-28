// Verify a radius by enumerating the deleted old sites first. GCC/Clang C++17.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

using Mask = __uint128_t;
using Sites = std::vector<int>;
constexpr int length = 117;
int radius = 0;
Mask seed = 0;
Sites oldSites, holes;
std::vector<Mask> allProgressions, singleHoleSupports[length];
long long tested = 0, positive = 0;

Mask bit(int x) { return Mask(1) << x; }
int population(Mask a) {
    return __builtin_popcountll((uint64_t)a) + __builtin_popcountll((uint64_t)(a >> 64));
}
bool progressionFree(Mask b) {
    for (int step = 1; 4*step < length; ++step) {
        if (b & (b >> step) & (b >> (2*step)) & (b >> (3*step)) & (b >> (4*step)))
            return false;
    }
    return true;
}
void add(Mask current, const Sites& possible, int first, int remaining) {
    if (!remaining) {
        if (progressionFree(current)) ++positive;
        return;
    }
    for (int j = first; j + remaining <= (int)possible.size(); ++j) {
        Mask next = current | bit(possible[j]);
        if (progressionFree(next)) add(next, possible, j+1, remaining-1);
    }
}
void complete(Mask lost, Mask anchor) {
    ++tested;
    Sites possible;
    for (int x : holes) {
        if (anchor & bit(x)) continue;
        const auto& supports = singleHoleSupports[x];
        if (std::all_of(supports.begin(), supports.end(), [lost](Mask s){return bool(s & lost);}))
            possible.push_back(x);
    }
    add((seed ^ lost) | anchor, possible, 0, radius+1-population(anchor));
}
void remainingOld(Mask lost, Mask keep, Mask anchor, int left, int start) {
    if (!left) { complete(lost, anchor); return; }
    for (int j = start; j+left <= (int)oldSites.size(); ++j) {
        Mask v = bit(oldSites[j]);
        if (!(v & (lost | keep))) remainingOld(lost | v, keep, anchor, left-1, j+1);
    }
}
void hitOld(Mask lost, Mask keep, Mask anchor, const std::vector<Mask>& supports, int left) {
    Mask used = 0, branch = 0;
    int lower = 0, width = 6;
    for (Mask s : supports) {
        if (s & lost) continue;
        Mask options = s & ~keep;
        int size = population(options);
        if (!size) return;
        if (size < width) { branch = options; width = size; }
        if (!(options & used)) { used |= options; if (++lower > left) return; }
    }
    if (!branch) { remainingOld(lost, keep, anchor, left, 0); return; }
    while (branch) {
        Mask one = branch & -branch;
        branch ^= one;
        hitOld(lost | one, keep, anchor, supports, left-1);
        keep |= one;
    }
}
int main(int argc, char** argv) {
    if (argc != 3) return 2;
    int mode;
    auto read = [](std::string_view s, int& value) {
        auto [end, err] = std::from_chars(s.data(), s.data()+s.size(), value);
        return err == std::errc{} && end == s.data()+s.size();
    };
    if (!read(argv[1], radius) || !read(argv[2], mode) || radius < 0 || radius > 48 ||
        (mode != 0 && mode != 1) || (mode && radius < 2)) return 2;
    for (const char* p="310849302114372954170374888707774710"; *p; ++p)
        seed = 10*seed + (*p-'0');
    seed >>= 1;
    for (int a=0; a<length; ++a) ((seed & bit(a)) ? oldSites : holes).push_back(a);
    for (int d=1; 4*d<length; ++d) for (int a=0; a+4*d<length; ++a) {
        Mask p=0;
        for (int i=0; i<5; ++i) p |= bit(a+i*d);
        allProgressions.push_back(p);
        if (population(p & ~seed) == 1)
            for (int x : holes) if (p & bit(x)) singleHoleSupports[x].push_back(p & seed);
    }
    if (!mode && radius < 7) {
        remainingOld(0, 0, 0, radius, 0);
    } else {
        std::stable_sort(holes.begin(), holes.end(), [](int a,int b) {
            return singleHoleSupports[a].size() < singleHoleSupports[b].size();
        });
        int group[length] = {};
        if (!mode) for (size_t i=0; i<holes.size(); ++i) group[holes[i]] = i % (radius/2);
        for (int i : holes) for (int j : holes) for (int k : holes) {
            if (!(i<j && j<k)) continue;
            if (mode && (i%5!=2 || j%5!=2 || k%5!=2)) continue;
            if (!mode && (group[i]!=group[j] || group[j]!=group[k])) continue;
            Mask anchor = bit(i) | bit(j) | bit(k);
            std::vector<Mask> supports;
            for (Mask p : allProgressions)
                if (!(p & ~(seed | anchor))) supports.push_back(p & seed);
            std::stable_sort(supports.begin(), supports.end(), [](Mask a, Mask b) {
                return population(a) < population(b);
            });
            hitOld(0, 0, anchor, supports, radius);
        }
    }
    std::cout << "radius " << radius << ", removal masks visited " << tested
              << ", witness occurrences " << positive << "\n";
}
