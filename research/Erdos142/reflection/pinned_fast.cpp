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
int halfLength, requiredPairs, target, midpoint, length;
Sites pins;
Mask forcedPairs;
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

// Every target is taken inside the interval [0,length). Endpoints specified
// by pins are forced independently of the choice of full pairs.
void buildEdges() {
    std::vector<Mask> candidates;
    for (int d=1;4*d<length;++d) for(int a=0;a+4*d<length;++a) {
        Mask folded=0;
        bool active=true;
        for(int k=0;k<5;++k) {
            int x=a+k*d, radius=std::abs(x-midpoint);
            if(x==midpoint || (pins & (Sites{1}<<x))) continue;
            if(radius>halfLength) {active=false;break;}
            folded|=bit(radius-1);
        }
        if(active) candidates.push_back(folded);
    }
    edges=minimalEdges(std::move(candidates));
}

bool freeSites(Sites sites){
    for(int d=1;4*d<length;++d)
        if(sites & (sites>>d) & (sites>>(2*d)) & (sites>>(3*d)) & (sites>>(4*d)))return false;
    return true;
}

// For each step, align the five term positions at their start. Four
// occupied positions rule out inserting a site at the remaining position.
Sites forbiddenInsertions(Sites s) {
    Sites blocked = s;
    for (int d=1; 4*d<length; ++d) {
        Sites b=s>>d, c=s>>(2*d), e=s>>(3*d), f=s>>(4*d);
        Sites firstTwo=s&b, lastTwo=e&f;
        blocked |= (b&c&lastTwo) | ((s&c&lastTwo)<<d)
                   | ((firstTwo&lastTwo)<<(2*d)) | ((firstTwo&c&f)<<(3*d))
                   | ((firstTwo&c&e)<<(4*d));
    }
    return blocked;
}

using Choices=std::vector<std::vector<int>>;
std::uint64_t viableCores=0;
void attach(Sites s,const Choices& choices,int start,int need){
    if(!need){++solutions;return;}
    for(int j=start;j+need<=int(choices.size());++j)for(int x:choices[j]){
        Sites next=s | (Sites{1}<<x);
        if(freeSites(next))attach(next,choices,j+1,need-1);
    }
}
void inspect(Mask core) {
    ++cores;
    Sites physical=(Sites{1}<<midpoint) | pins;
    for(int r=1;r<=halfLength;++r)if(core & bit(r-1))
        physical |= (Sites{1}<<(midpoint-r)) | (Sites{1}<<(midpoint+r));
    if(!freeSites(physical))std::abort();
    Sites open=~forbiddenInsertions(physical);
    int need=target-__builtin_popcountll(std::uint64_t(physical>>64))-__builtin_popcountll(std::uint64_t(physical));
    if(need<0)return;
    int available=0;
    for(int r=1;r<length-midpoint;++r) {
        Sites ends=Sites{1}<<(midpoint+r);
        if(r<=midpoint)ends|=Sites{1}<<(midpoint-r);
        if(!(ends&physical) && (ends&open))++available;
    }
    if(available<need)return;
    ++viableCores;
    Choices choices;
    for(int r=1;r<length-midpoint;++r){
        int right=midpoint+r, left=midpoint-r;
        Sites ends=(Sites{1}<<right) | (left<0?0:Sites{1}<<left);
        if(ends & physical)continue;
        std::vector<int> sites;
        if((open>>right)&1)sites.push_back(right);
        if(left>=0 && ((open>>left)&1))sites.push_back(left);
        if(!sites.empty())choices.push_back(std::move(sites));
    }
    attach(physical,choices,0,need);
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
int main(int argc,char**argv){
    int pinWidth;
    if(argc!=6 || !parse(argv[1],length) || !parse(argv[2],midpoint) ||
       !parse(argv[3],requiredPairs) || !parse(argv[4],target) || !parse(argv[5],pinWidth) ||
       length<3 || length>117 || midpoint<1 || midpoint>(length-1)/2 || requiredPairs<1 ||
       requiredPairs>midpoint || target<1+2*requiredPairs || target>length || pinWidth<0 || pinWidth>length) return 2;
    halfLength=midpoint;
    for(int i=0;i<pinWidth;++i)pins |= (Sites{1}<<i) | (Sites{1}<<(length-1-i));
    for(int r=1;r<=halfLength;++r)if((pins>>(midpoint-r)) & (pins>>(midpoint+r)) & 1)
        forcedPairs |= bit(r-1);
    buildEdges();
    enumerate(forcedPairs,0);
    std::cout<<"midpoint "<<midpoint<<" pairs "<<requiredPairs<<" target "<<target
             <<" cores "<<cores<<" viable "<<viableCores<<" solutions "<<solutions<<" nodes "<<nodes<<std::endl;
}
