// Enumerate symmetric cores and complete them with singleton mirror pairs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>

using Word = std::uint64_t;
using Sites = __uint128_t;
constexpr int limit = 117;
struct MirrorSearch {
    int n, target, defects, pairs, centre, full;
    std::array<int, limit+1> cap{};
    std::vector<int> windowLengths;
    std::vector<Word> incident[limit/2+1];
    Word universe;
    std::uint64_t nodes=0, cores=0, solutions=0;
    Sites example=0;

    static Sites site(int x) { return Sites(1)<<x; }
    static Word pairBit(int x) { return Word(1)<<x; }
    static int count(Word w) { return __builtin_popcountll(w); }

    MirrorSearch(int length,int size,int single,const std::array<int,limit+1>& bounds):
        n(length),target(size),defects(single),pairs(n/2),centre((size-single)%2),
        full((size-single)/2),cap(bounds),universe(pairBit(pairs)-1) {
        for(int len=1;len<=pairs;++len)
            if(cap[len] < cap[len-1]+1) windowLengths.push_back(len);
        std::set<Word> clauses;
        for(int d=1;4*d<n;++d) for(int a=0;a+4*d<n;++a) {
            Word clause=0;
            bool possible=true;
            for(int j=0;j<5;++j) {
                int x=a+j*d, i=std::min(x,n-1-x);
                if(i==pairs) {
                    if(!centre) possible=false;
                } else clause |= pairBit(i);
            }
            if(possible) clauses.insert(clause);
        }
        std::vector<Word> order(clauses.begin(),clauses.end()), kept;
        std::stable_sort(order.begin(),order.end(),[](Word a,Word b){return count(a)<count(b);});
        for(Word c:order) {
            if(std::any_of(kept.begin(),kept.end(),[c](Word sub){return (c&sub)==sub;}))
                continue;
            kept.push_back(c);
            for(int i=0;i<pairs;++i) if(c&pairBit(i)) incident[i].push_back(c);
        }
    }
    bool free(Sites s) const {
        for(int d=1;4*d<n;++d)
            if(s & (s>>d) & (s>>(2*d)) & (s>>(3*d)) & (s>>(4*d))) return false;
        return true;
    }
    void attach(Sites s,const std::vector<int>& eligible,int start,int need,Word used) {
        if(need==0) { ++solutions; if(!example) example=s; return; }
        for(int j=start;j+need<=(int)eligible.size();++j) {
            int x=eligible[j]; Word p=pairBit(std::min(x,n-1-x));
            if(used&p) continue;
            Sites next=s|site(x);
            if(need==defects || free(next)) attach(next,eligible,j+1,need-1,used|p);
        }
    }
    void complete(Word chosen,Sites s) {
        ++cores;
        if(!defects) {++solutions;if(!example)example=s;return;}
        std::vector<int> eligible;
        for(int i=0;i<pairs;++i) if(!(chosen&pairBit(i)) && free(s|site(i))) {
            eligible.push_back(i); eligible.push_back(n-1-i);
        }
        attach(s,eligible,0,defects,0);
    }
    bool prefixOK(Word chosen,int depth) const {
        for(int len:windowLengths) {
            if(len>depth) break;
            Word window=(chosen>>(depth-len))&(pairBit(len)-1);
            if(count(window)>cap[len])return false;
        }
        return true;
    }
    void dfs(int depth,int selected,Word chosen,Word forbidden,Sites s) {
        ++nodes;
        int outerSingles=std::min(defects,depth-selected);
        if(2*selected+outerSingles+cap[n-2*depth]<target ||
           2*(target-cap[n-depth]-selected)>outerSingles) return;
        if(selected==full) {complete(chosen,s);return;}
        Word left=universe & ~(pairBit(depth)-1) & ~forbidden;
        if(count(left)<full-selected) return;
        Word b=pairBit(depth);
        if(left&b) {
            Word next=chosen|b, blocked=forbidden;
            bool legal=true;
            for(Word c:incident[depth]) {
                Word missing=c & ~next;
                if(!missing){legal=false;break;}
                if((missing & (missing-1))==0)blocked |= missing;
            }
            if(legal && prefixOK(next,depth+1))
                dfs(depth+1,selected+1,next,blocked,s|site(depth)|site(n-1-depth));
        }
        dfs(depth+1,selected,chosen,forbidden,s);
    }
    void run() {
        if(target<defects || (centre && !(n&1)) || full+defects>pairs) return;
        dfs(0,0,0,0,centre?site(pairs):0);
    }
};

int main(int argc,char** argv) {
    if(argc!=6) return 2;
    int n=std::atoi(argv[1]), target=std::atoi(argv[2]);
    int low=std::atoi(argv[3]), high=std::atoi(argv[4]);
    if(n<1 || n>limit || target<0 || target>n || low<0 || high<low || high>n/2) return 2;
    std::array<int,limit+1> bounds{};
    for(int l=1;l<=limit;++l)bounds[l]=l;
    std::ifstream data(argv[5]); if(!data)return 2;
    int l,v; while(data>>l>>v) if(l>=1 && l<=limit)bounds[l]=v;
    for(int i=1;i<=limit;++i)bounds[i]=std::min(bounds[i],bounds[i-1]+1);
    for(int t=low;t<=high;++t) {
        MirrorSearch search(n,target,t,bounds);
        search.run();
        std::cout<<n<<" "<<target<<" "<<t<<" nodes "<<search.nodes<<" cores "<<search.cores
                 <<" solutions "<<search.solutions;
        if(search.example)std::cout<<" witness "<<(std::uint64_t)(search.example>>64)
                                   <<" "<<(std::uint64_t)search.example;
        std::cout<<std::endl;
    }
}
