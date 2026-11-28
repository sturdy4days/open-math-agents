// Enumerate five-AP-free integer sets up to translation, with a distinguished
// member at the origin. Only the full pairs must lie in the central interval.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string_view>
#include <vector>

using Mask = std::uint64_t;
using Sites = __uint128_t;
constexpr int maxHalfLength = 58;
int halfLength, requiredPairs, target;
std::vector<Mask> edges;
std::uint64_t nodes = 0, cores = 0, solutions = 0;

Mask bit(int x) { return Mask(1) << x; }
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
            for (int j = 0; j < 5; ++j) {
                int radius = std::abs(a + j*d);
                if (radius) folded |= bit(radius-1);
            }
            candidates.push_back(folded);
        }
    }
    edges = minimalEdges(std::move(candidates));
}

// Store sites relative to the leftmost occupied integer. The origin is the
// centre of the core and can move right in the mask when adding a negative site.
struct Placement {
    Sites bits;
    int first;
    int last;
};
int maxDiameter;
std::uint64_t viableCores=0;

bool progressionFree(Sites bits, int diameter) {
    for(int d=1;4*d<=diameter;++d) {
        if(bits & (bits>>d) & (bits>>(2*d)) & (bits>>(3*d)) & (bits>>(4*d))) return false;
    }
    return true;
}
bool insert(const Placement& old, int x, Placement& next) {
    const int first=std::min(old.first,x), last=std::max(old.last,x);
    if(last-first>maxDiameter) return false;
    next={ (old.bits<<(old.first-first)) | (Sites{1}<<(x-first)),first,last };
    return progressionFree(next.bits,last-first);
}
void orientations(const Placement& s, const std::vector<int>& radii, int start, int need) {
    if(!need) {
        ++solutions;
        if(solutions==1)
            std::cout<<"first witness "<<s.first<<" "<<std::uint64_t(s.bits>>64)
                     <<" "<<std::uint64_t(s.bits)<<std::endl;
        return;
    }
    for(int j=start;j+need<=int(radii.size());++j) {
        for(int x : {radii[j],-radii[j]}) {
            Placement next;
            if(insert(s,x,next)) orientations(next,radii,j+1,need-1);
        }
    }
}
void inspect(Mask core) {
    ++cores;
    const int outer=core ? 64-__builtin_clzll(core) : 0;
    Placement s{Sites{1}<<outer,-outer,outer};
    for(int r=1;r<=outer;++r) if(core & bit(r-1))
        s.bits |= (Sites{1}<<(outer-r)) | (Sites{1}<<(outer+r));
    if(!progressionFree(s.bits,2*outer)) std::abort();
    std::vector<int> eligible;
    for(int r=1;r<=maxDiameter-outer;++r) {
        if(r<=outer && (core & bit(r-1))) continue;
        Placement trial;
        if(insert(s,r,trial)) eligible.push_back(r);
    }
    int need=target-1-2*requiredPairs;
    if(int(eligible.size())>=need){
        ++viableCores;
        orientations(s,eligible,0,need);
    }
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
    if(argc!=5 || !parse(argv[1],halfLength) || !parse(argv[2],requiredPairs) ||
       !parse(argv[3],maxDiameter) || !parse(argv[4],target) || halfLength<1 ||
       halfLength>58 || requiredPairs<1 || requiredPairs>halfLength ||
       maxDiameter<2*halfLength || maxDiameter>116 ||
       target<1+2*requiredPairs || target>maxDiameter+1) return 2;
    buildEdges();
    enumerate(0,0);
    std::cout << "radius_bound "<<halfLength<<" pairs "<<requiredPairs<<" diameter "<<maxDiameter
              <<" target "<<target<<" cores "<<cores<<" viable "<<viableCores
              <<" solutions "<<solutions<<" nodes "<<nodes<<std::endl;
}
