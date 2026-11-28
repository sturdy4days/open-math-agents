#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>

using Word=std::uint64_t;
using Sites=__uint128_t;
constexpr int maximumLength=117;

int intervalBound[maximumLength+1];
int symmetricBound[2][maximumLength+1];
struct Search {
    int n, half, target, defect, center, pairsWanted;
    bool stopOnFirst;
    std::vector<Word> forbiddenAt[maximumLength/2+1];
    std::vector<int> suffixLengths;
    std::uint64_t nodes=0, cores=0, solutions=0;
    Sites first=0;
    static Word flag(int i) {return Word{1}<<i;}
    static Sites site(int i) {return Sites{1}<<i;}
    Search(int length,int size,int delta,bool firstOnly):
        n(length), half(length/2), target(size), defect(delta), center((size-delta)%2),
        pairsWanted((size-delta)/2), stopOnFirst(firstOnly) {
        std::set<Word> edges;
        for(int a=0;a<n;++a)for(int end=a+4;end<n;end+=4){
            int step=(end-a)/4;
            Word bits=0;
            bool active=true;
            for(int x=a;x<=end;x+=step){
                int u=std::min(x,n-1-x);
                if(u==half){
                    if(!center)active=false;
                }else bits|=flag(u);
            }
            if(active)edges.insert(bits);
        }
        std::vector<Word> kept;
        for(Word bits:edges){
            if(std::any_of(kept.begin(),kept.end(),[bits](Word e){return (e&bits)==e;}))continue;
            int depth=63-__builtin_clzll(bits);
            forbiddenAt[depth].push_back(bits^flag(depth));
            kept.push_back(bits);
        }
        for(int l=1;l<=half;++l)if(intervalBound[l]<=intervalBound[l-1])suffixLengths.push_back(l);
    }
    bool valid(Sites a) const {
        for(int d=1;4*d<n;++d)
            if(a & (a>>d) & (a>>(2*d)) & (a>>(3*d)) & (a>>(4*d)))return false;
        return true;
    }
    // Consider one mirror pair at a time; a singleton may use either end.
    void complete(Sites current,Word chosen,int i,int remain){
        if(!remain){if(!solutions)first=current;++solutions;return;}
        for(;i+remain<=half;++i){
            if(chosen&flag(i))continue;
            for(int x:{i,n-1-i}){
                Sites next=current|site(x);
                if(valid(next))complete(next,chosen,i+1,remain-1);
            }
        }
    }
    void visit(int i,int selected,Word chosen,Sites physical){
        if(stopOnFirst && solutions)return;
        ++nodes;
        int coreNeed=target-defect-2*selected;
        if(i && coreNeed>symmetricBound[center][n-2*i])return;
        if(coreNeed>intervalBound[n-2*i] || pairsWanted-selected>half-i)return;
        int outsideCapacity=std::min(defect,i-selected);
        if(2*selected+outsideCapacity+intervalBound[n-2*i]<target ||
             2*(target-selected-intervalBound[n-i])>outsideCapacity)return;
        if(selected==pairsWanted){++cores;complete(physical,chosen,0,defect);return;}
        if(i==half)return;
        bool include=true;
        for(Word need:forbiddenAt[i])if((chosen&need)==need){include=false;break;}
        Word added=chosen|flag(i);
        if(include)for(int len:suffixLengths){
            if(len>i+1)break;
            Word window=(added>>(i+1-len))&(flag(len)-1);
            if(__builtin_popcountll(window)>intervalBound[len]){include=false;break;}
        }
        if(include)visit(i+1,selected+1,added,physical|site(i)|site(n-1-i));
        visit(i+1,selected,chosen,physical);
    }
    void run(){
        if(target<defect || pairsWanted+defect>half)return;
        visit(0,0,0,center?site(half):0);
    }
};

int main(int argc,char** argv){
    if(argc!=5)return 2;
    std::ifstream caps(argv[1]);if(!caps)return 2;
    int n=std::atoi(argv[2]),target=std::atoi(argv[3]),maxDefect=std::atoi(argv[4]);
    if(n%2!=1 || n>maximumLength || n<1 || target<0 || target>n || maxDefect<0 || maxDefect>n/2)return 2;
    for(int i=1;i<=n;++i)intervalBound[i]=i;
    int length,cap;
    while(caps>>length>>cap)if(1<=length && length<=n)intervalBound[length]=cap;
    for(int i=1;i<=n;++i)intervalBound[i]=std::min(intervalBound[i],1+intervalBound[i-1]);
    symmetricBound[0][1]=0;symmetricBound[1][1]=1;
    for(int l=3;l<=n;l+=2){
        for(int center=0;center<=1;++center){
            int previous=symmetricBound[center][l-2], next=previous+2;
            symmetricBound[center][l]=previous;
            if(next<=intervalBound[l]){
                Search trial(l,next,0,true);trial.run();
                if(trial.solutions)symmetricBound[center][l]=next;
            }
        }
        std::cout<<"profile "<<l<<" "<<symmetricBound[0][l]<<" "<<symmetricBound[1][l]<<std::endl;
    }
    for(int t=0;t<=maxDefect;++t){
        Search exact(n,target,t,false);exact.run();
        std::cout<<"search "<<t<<" nodes "<<exact.nodes<<" cores "<<exact.cores<<" solutions "<<exact.solutions;
        if(exact.first)std::cout<<" witness "<<(std::uint64_t)(exact.first>>64)<<" "<<(std::uint64_t)exact.first;
        std::cout<<std::endl;
    }
}
