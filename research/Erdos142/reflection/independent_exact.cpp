// Check singleton extensions of symmetric cores with prescribed outermost radius.
// Build with g++ -std=c++17 -O3. Run as ./count exact_radius pairs diameter singles.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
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

Sites symmetricSites(Bits chosen, int outer) {
    return (Sites{1} << outer) | (Sites{chosen} << (outer+1))
           | (reverseBits(chosen) >> (64-outer));
}

Sites eligible(Bits chosen) {
    // Bit outer is the centre. Every positive singleton compatible with the
    // diameter lies between bit outer+1 and bit diameter, inclusively.
    const int outer = 64-__builtin_clzll(chosen);
    const Sites sites = symmetricSites(chosen, outer);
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
    return (domain & ~blocked) >> (outer+1);
}

int goalSingles;
Bits viable = 0;
Sites solutions = 0;
int siteCount(Sites s) { return count(Bits(s)) + count(Bits(s >> 64)); }

bool freeOfAP(Sites sites) {
    for (int d = 1; 4*d <= diameter; ++d) {
        if (sites & (sites>>d) & (sites>>(2*d)) & (sites>>(3*d)) & (sites>>(4*d))) return false;
    }
    return true;
}

void orient(Sites sites, Bits radii, int needed, int lo, int hi) {
    if (needed==0) {
        ++solutions;
        return;
    }
    while (count(radii)>=needed) {
        const int r = first(radii);
        radii &= radii-1;
        for (int x : {r,-r}) {
            const int left = std::min(x,lo), right = std::max(x,hi);
            if (right-left > diameter) continue;
            const Sites extended = sites | (Sites{1} << (diameter-radius+x));
            if (freeOfAP(extended)) orient(extended,radii,needed-1,left,right);
        }
    }
}

void audit(Bits chosen) {
    const Sites available = eligible(chosen);
    const int amount = siteCount(available);
    if (amount < goalSingles) return;
    ++viable;
    ++histogram[minPairs][amount];
    // Shift so the furthest negative singleton is at bit zero. The positive
    // radii are at most diameter - radius <= 63, so their mask fits in Bits.
    const Sites core = symmetricSites(chosen,radius) << (diameter-2*radius);
    orient(core,Bits(available),goalSingles,-radius,radius);
}

void freeChoices(Bits fixed, Bits undecided) {
    const int needed = minPairs-count(fixed);
    if (needed < 0 || count(undecided) < needed) return;
    if (!needed) {
        audit(fixed);
        return;
    }
    const Bits next = undecided & -undecided;
    freeChoices(fixed, undecided ^ next);
    freeChoices(fixed | next, undecided ^ next);
}

// Every completion contains fixed and is contained in may. A remaining
// forbidden support is hit by deleting its first absent member in branch order.
struct Workspace {
    std::array<std::vector<Bits>,6> rows;
    std::vector<Bits> active;
};
std::array<Workspace,maxRadius+1> work;

void traverse(Bits may, Bits fixed, const std::vector<Bits>& active, int depth) {
    ++nodes;
    const int needed = minPairs-count(fixed);
    if (needed < 0) return;
    if (!needed) {
        if (freeOfAP(symmetricSites(fixed,radius))) audit(fixed);
        return;
    }
    // An eligible radius of the final core must already be eligible now. Each
    // of the still-needed full pairs also consumes a distinct eligible radius.
    if (needed <= 10 && siteCount(eligible(fixed)) < goalSingles+needed) return;
    int budget = count(may)-minPairs;
    if (budget < 0) return;
    auto &rows = work[depth].rows;
    for (auto &row : rows) row.clear();
    auto &next = work[depth].active;
    next.clear();
    for (Bits edge : active) {
        if (edge & ~may) continue;
        const Bits w = edge & ~fixed;
        if (!w) return;
        if (!(w & (w-1))) {
            may ^= w;
            if (--budget < 0) return;
        } else {
            rows[count(w)].push_back(w);
            // Chosen coordinates stay chosen in every descendant, and a hit
            // support stays hit; only these residual supports can matter below.
            next.push_back(w);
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
        traverse(may ^ v, fixed, next, depth+1);
        fixed |= v;
        branch ^= v;
    }
}

bool parse(std::string_view s, int &out) {
    const auto result = std::from_chars(s.data(), s.data()+s.size(), out);
    return result.ec == std::errc{} && result.ptr == s.data()+s.size();
}

std::string decimal(Sites x) {
    std::string out;
    do {
        out += char('0' + x%10);
        x /= 10;
    } while (x);
    std::reverse(out.begin(),out.end());
    return out;
}

int main(int argc, char** argv) {
    if (argc != 5 || !parse(argv[1],radius) || !parse(argv[2],minPairs)
        || !parse(argv[3],diameter) || !parse(argv[4],goalSingles)
        || radius < 1 || radius > maxRadius || minPairs < 1 || minPairs > radius
        || diameter < 2*radius || diameter > maxDiameter || diameter-radius > 63
        || goalSingles < 1 || goalSingles > maxDiameter) {
        std::fprintf(stderr,"usage: count exact_radius pairs diameter singles (diameter-radius <= 63)\n");
        return 2;
    }
    makeSupports();
    traverse((Bits{1} << radius)-1, bit(radius), supports, 0);
    std::printf("viable %llu solutions %s pairs %d singles %d\n",
                (unsigned long long)viable,decimal(solutions).c_str(),minPairs,goalSingles);
    std::printf("radius %d diameter %d nodes %llu\n",radius,diameter,(unsigned long long)nodes);
    std::printf("eligible-radius histogram");
    for (int j = goalSingles; j <= diameter; ++j) {
        if (histogram[minPairs][j]) std::printf(" %d:%llu",j,(unsigned long long)histogram[minPairs][j]);
    }
    std::puts("");
}
