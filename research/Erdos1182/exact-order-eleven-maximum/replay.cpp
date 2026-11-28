// Independent C++17 verifier. This translation unit has no graph-search or
// canonical-labeling library. Every admissible coloring is covered explicitly.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using U=uint32_t;using L=uint64_t;using Graph=std::array<U,22>;
static U bit(int i){return U(1)<<i;}
static int cnt(U s){return __builtin_popcount(s);}
static int index_of(U s){return __builtin_ctz(s);}
static void require(bool ok,const char* msg){if(!ok){std::cerr<<msg<<'\n';std::exit(1);}}
static L field(std::ifstream&in,L maximum){
    L a=0;int shift=0;L bound=maximum;
    while(bound){int x=in.get();require(x>=0,"truncated proof stream");a|=L(x)<<shift;shift+=8;bound>>=8;}
    require(a<=maximum,"out-of-range field");return a;
}
static std::vector<Graph> atlas(const std::string&dir,int n){
    char path[90];snprintf(path,sizeof(path),"%s/%02d.g6",dir.c_str(),n);
    std::ifstream in(path);require(in.good(),"missing atlas level");std::vector<Graph> res;std::string row;
    while(std::getline(in,row)){
        require(row.size()==size_t(1+(n*(n-1)/2+5)/6)&&row[0]==63+n,"bad graph6 row");
        Graph h{};int pos=0;
        for(int j=0;j<n;j++)for(int i=0;i<j;i++,pos++){
            int x=row[1+pos/6]-63;require(0<=x&&x<64,"bad graph6 byte");
            if((x>>(5-pos%6))&1){h[i]|=bit(j);h[j]|=bit(i);}
        }
        for(int j=0;j<n;j++)for(int i=0;i<j;i++)
            require(bool(h[i]&bit(j))!=bool(h[i]&h[j]),"atlas graph is not maximal triangle-free");
        res.push_back(h);
    }return res;
}
static Graph augment(const Graph&p,int n,U s){
    Graph h=p;for(int i=0;i<n;i++)if(s&bit(i))h[i]=(p[i]&~s)|bit(n);
    h[n]=s;return h;
}
// If this test is true, deleting the last vertex is one of the three
// stipulated ways to choose a predecessor of this maximal triangle-free graph.
static bool admissible(const Graph&p,int n,U s){
    U outside=(bit(n)-1)^s;
    for(U b=outside;b;b&=b-1)if(!(s&p[index_of(b)]))return false;
    bool independent=true;int d=cnt(s);bool minimum=true;
    for(int i=0;i<n;i++){
        bool added=bool(s&bit(i));U q=p[i];
        if(added){independent &= !(q&s);q=(q&~s)|bit(n);}
        if(cnt(q)<d)minimum=false;
    }
    bool clone=false;for(int i=0;i<n;i++)clone|=p[i]==s;
    if(!clone&&!independent&&!minimum)return false;
    Graph h=augment(p,n,s);bool twins=false;U witnesses=0;
    for(int i=0;i<=n;i++)for(int j=0;j<i;j++){
        U common=h[i]&h[j];
        if(h[i]&bit(j)){require(!common,"invalid augmentation triangle");continue;}
        if(!common)return false;
        if(h[i]==h[j])twins=true;
        if((common&(common-1))==0)witnesses|=common;
    }
    return clone||(!twins&&(independent||(minimum&&witnesses==bit(n+1)-1)));
}
static void coverage(const Graph&p,int n,const std::vector<unsigned>&covered,unsigned token,
                     const std::vector<std::vector<U>>&by_size){
    U all=bit(n)-1;
    auto check=[&](U s){if(covered[s]!=token)require(!admissible(p,n,s),"uncovered admissible extension");};
    int minimum=n;std::vector<U> equalpairs;
    for(int i=0;i<n;i++){
        minimum=std::min(minimum,cnt(p[i]));check(p[i]);
    }
    for(int i=0;i<n;i++){
        U group=0;for(int j=0;j<n;j++)if(p[i]==p[j])group|=bit(j);
        // If three old twins occur, two are both selected or both excluded,
        // so every augmentation still has twins and a priority root is a clone.
        if(cnt(group)>=3)return;
        if(cnt(group)==2&&i==index_of(group))equalpairs.push_back(group);
    }
    auto check_nonclone=[&](U s){
        for(U pair:equalpairs)if((s&pair)==0||(s&pair)==pair)return;
        check(s);
    };
    // Enumerate all neighborhoods up to the single old minimum plus one.
    // Larger neighborhoods can be eligible only if independent or a clone.
    int limit=std::min(n,minimum+1);
    for(int k=0;k<=limit;k++)for(U s:by_size[k])check_nonclone(s);
    auto independent=[&](auto&&self,U todo,U chosen,int size)->void{
        if(size>limit)check_nonclone(chosen);
        if(size+cnt(todo)<=limit)return;
        while(todo){U b=todo&-todo;todo^=b;self(self,todo&~p[index_of(b)],chosen|b,size+1);}
    };
    independent(independent,all,0,0);
}
static void level(const std::string&dir,int n,L mask){
    auto parents=atlas(dir,n),dest=atlas(dir,n+1);
    if(n==0)require(parents.size()==1,"wrong base inventory");
    if(n==20)require(dest.empty(),"final inventory is occupied");
    char path[90];snprintf(path,sizeof(path),"%s/%02d.proof",dir.c_str(),n);
    std::ifstream in(path,std::ios::binary);require(in.good(),"missing proof file");
    std::vector<std::vector<U>> by_size(n+1);U all=bit(n)-1;
    for(U s=0;s<=all;s++)by_size[cnt(s)].push_back(s);
    std::vector<unsigned> covered(all+1,0);L fact[22]{1};
    for(int i=1;i<=std::min(20,n+1);i++)fact[i]=i*fact[i-1];
    L power=1;for(int i=0;i<11;i++)power*=n+1;L blues=0,perms=0;
    for(size_t pi=0;pi<parents.size();pi++){
        const auto&p=parents[pi];unsigned token=pi+1;unsigned records=field(in,65535);
        for(unsigned rec=0;rec<records;rec++){
            U s=field(in,all);unsigned where=field(in,dest.size());
            require(covered[s]!=token,"duplicate witness assignment");covered[s]=token;
            Graph h=augment(p,n,s);int f[22]{};
            if(where==0){
                require(n+1>=11,"target does not fit");L word=field(in,power-1);U used=0;
                for(int i=10;i>=0;i--){f[i]=word%(n+1);word/=n+1;
                    require(!(used&bit(f[i])),"blue placement is not injective");used|=bit(f[i]);}
                for(int j=1;j<11;j++)for(int i=0;i<j;i++)
                    if(!(mask>>(j*(j-1)/2+i)&1))require(!(h[f[i]]&bit(f[j])),"red edge in placement");
                ++blues;
            }else{
                require(n+1<=20,"unexpected terminal permutation");L rank=field(in,fact[n+1]-1);
                U unused=bit(n+1)-1;
                for(int i=0;i<=n;i++){
                    L next=rank/fact[n-i];rank%=fact[n-i];U b=unused;
                    for(L j=0;j<next;j++)b&=b-1;
                    require(b,"invalid permutation");f[i]=index_of(b);unused^=bit(f[i]);
                }
                const Graph&to=dest[where-1];
                for(int i=0;i<=n;i++)for(int j=0;j<i;j++)
                    require(bool(to[i]&bit(j))==bool(h[f[i]]&bit(f[j])),"incorrect isomorphism");
                ++perms;
            }
        }
        coverage(p,n,covered,token,by_size);
    }
    require(in.peek()==EOF,"trailing proof bytes");
    std::cout<<dir<<" "<<n<<" parents "<<parents.size()<<" toNext "<<perms<<" blue "<<blues<<std::endl;
}
int main(int ac,char**av){
    require(ac==2||ac==4,"usage: replay first|second [lo hi]");std::string dir=av[1];
    require(dir=="first"||dir=="second","unknown target");L holes=dir=="first"?17635291972269ULL:2286572151ULL;
    int lo=ac==4?std::stoi(av[2]):0,hi=ac==4?std::stoi(av[3]):20;
    require(lo>=0&&hi<=20&&lo<=hi,"invalid order interval");for(int n=lo;n<=hi;n++)level(dir,n,holes);
}
