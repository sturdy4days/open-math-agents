// Count reflection-symmetric 5-AP-free cores, by pairs and admissible singleton radii.
// Build with g++ -std=c++17 -O3. Run as ./count radius min_pairs diameter.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string_view>
#include <vector>

using Bits = std::uint64_t;
using Sites = __uint128_t;
constexpr int maxRadius = 58;
constexpr int maxDiameter = 116;
int radius, minPairs, diameter;
std::array<int, maxRadius + 1> score{};
std::array<std::array<Bits, maxDiameter + 1>, maxRadius + 1> histogram{};
std::vector<Bits> supports;
Bits nodes = 0;

Bits bit(int r) { return Bits{1} << (r - 1); }
int count(Bits set) { return __builtin_popcountll(set); }
int first(Bits set) { return 1 + __builtin_ctzll(set); }

void makeSupports() {
    // Endpoints determine the common difference. Fold each support about zero.
    for (int a = -radius; a <= radius; ++a) {
        for (int b = a + 4; b <= radius; b += 4) {
            Bits edge = 0;
            for (int j = 0; j < 5; ++j) {
                const int r = std::abs(a + (b-a)/4*j);
                if (r) edge |= bit(r);
            }
            supports.push_back(edge);
        }
    }
    std::sort(supports.begin(), supports.end());
    supports.erase(std::unique(supports.begin(),supports.end()), supports.end());
    for (Bits edge : supports) {
        for (Bits members = edge; members; members &= members-1)
            score[first(members)] += 1 << (5-count(edge));
    }
    std::sort(supports.begin(), supports.end(), [](Bits a, Bits b) {
        return count(a) == count(b) ? __builtin_bswap64(a) < __builtin_bswap64(b)
                                    : count(a) < count(b);
    });
}

Bits reverseBits(Bits x) {
    x = ((x >> 1) & 0x5555555555555555ULL) | ((x & 0x5555555555555555ULL) << 1);
    x = ((x >> 2) & 0x3333333333333333ULL) | ((x & 0x3333333333333333ULL) << 2);
    x = ((x >> 4) & 0x0f0f0f0f0f0f0f0fULL) | ((x & 0x0f0f0f0f0f0f0f0fULL) << 4);
    return __builtin_bswap64(x);
}

void audit(Bits chosen) {
    // Bit outer is the centre. Every positive singleton compatible with the
    // diameter lies between bit outer+1 and bit diameter, inclusively.
    const int outer = 64-__builtin_clzll(chosen);
    const Sites sites = (Sites{1} << outer) | (Sites{chosen} << (outer+1))
                      | (reverseBits(chosen) >> (64-outer));
    Sites blocked = sites;
    for (int d = 1; 4*d <= diameter; ++d) {
        const Sites b = sites >> d;
        const Sites c = sites >> (2*d);
        const Sites e = sites >> (3*d);
        const Sites f = sites >> (4*d);
        // Each term marks the missing position in an otherwise occupied 5-AP.
        const Sites left = sites & b;
        const Sites right = e & f;
        blocked |= (b & c & right) | ((sites & c & right) << d)
                  | ((left & right) << (2*d)) | ((left & c & f) << (3*d))
                  | ((left & c & e) << (4*d));
    }
    const Sites domain = (Sites{1} << (diameter+1)) - 1;
    const Sites available = (domain & ~blocked) >> (outer+1);
    const int number = count(Bits(available)) + count(Bits(available >> 64));
    ++histogram[count(chosen)][number];
}

void freeChoices(Bits fixed, Bits undecided) {
    if (count(fixed) + count(undecided) < minPairs) return;
    if (!undecided) {
        audit(fixed);
        return;
    }
    const Bits next = undecided & -undecided;
    freeChoices(fixed, undecided ^ next);
    freeChoices(fixed | next, undecided ^ next);
}

// Every completion contains fixed and is contained in may. A remaining
// forbidden support is hit by deleting its first absent member in branch order.
void traverse(Bits may, Bits fixed) {
    ++nodes;
    int budget = count(may)-minPairs;
    if (budget < 0) return;
    std::array<std::vector<Bits>,6> rows;
    for (Bits edge : supports) {
        if (edge & ~may) continue;
        const Bits w = edge & ~fixed;
        if (!w) return;
        if (!(w & (w-1))) {
            may ^= w;
            if (--budget < 0) return;
        } else {
            rows[count(w)].push_back(w);
        }
    }
    Bits packed = 0, branch = 0;
    for (int width = 2; width <= 5; ++width) {
        for (Bits w : rows[width]) {
            // A later forced deletion in the first pass may already hit this row.
            if (w & ~may) continue;
            if (!branch) branch = w;
            if (!(w & packed)) {
                packed |= w;
                if (--budget < 0) return;
            }
        }
    }
    if (!branch) {
        freeChoices(fixed, may & ~fixed);
        return;
    }
    while (branch) {
        int candidate = first(branch);
        for (Bits w = branch & (branch-1); w; w &= w-1) {
            if (score[first(w)] > score[candidate]) candidate = first(w);
        }
        const Bits v = bit(candidate);
        traverse(may ^ v, fixed);
        fixed |= v;
        branch ^= v;
    }
}

bool parse(std::string_view s, int &out) {
    const auto result = std::from_chars(s.data(), s.data()+s.size(), out);
    return result.ec == std::errc{} && result.ptr == s.data()+s.size();
}

int main(int argc, char** argv) {
    if (argc != 4 || !parse(argv[1],radius) || !parse(argv[2],minPairs)
        || !parse(argv[3],diameter) || radius < 1 || radius > maxRadius
        || minPairs < 1 || minPairs > radius || diameter < 2*radius || diameter > maxDiameter) {
        std::fprintf(stderr,"usage: count radius min_pairs diameter (1..58, 1..radius, 2*radius..116)\n");
        return 2;
    }
    makeSupports();
    traverse((Bits{1} << radius)-1, 0);
    std::printf("radius %d diameter %d nodes %llu\n",radius,diameter,(unsigned long long)nodes);
    for (int k = minPairs; k <= radius; ++k) {
        Bits total = 0;
        for (Bits amount : histogram[k]) total += amount;
        std::printf("pairs %d total %llu bins",k,(unsigned long long)total);
        for (int j = 0; j <= diameter; ++j) {
            if (histogram[k][j]) std::printf(" %d:%llu",j,(unsigned long long)histogram[k][j]);
        }
        std::puts("");
    }
}
