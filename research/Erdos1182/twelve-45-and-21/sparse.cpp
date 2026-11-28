#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint16_t;
using Graph=array<U,12>;
unsigned bit(int i){return 1u<<i;}
int cardinal(U v){return popcount(v);}
int first(U v){return countr_zero(v);}
struct Pattern {int n;Graph rows;};
struct Search {
 int k,n;
 const Graph &p,&g;
 Graph mapping{};
 bool dfs(U roles,U available,Graph domain){
  if(!roles)return true;
  int choice=-1,score=10000;
  for(U a=roles;a;a&=a-1){
   int i=first(a),size=cardinal(domain[i]&available);
   if(!size)return false;int cost=32*size-cardinal(p[i]&roles);
   if(cost<score){score=cost;choice=i;}
  }
  U later=roles^bit(choice);
  for(U a=domain[choice]&available;a;a&=a-1){
   int j=first(a);auto d=domain;
   for(U neighbors=p[choice]&later;neighbors;neighbors&=neighbors-1)d[first(neighbors)]&=g[j];
   if(dfs(later,available^bit(j),d)){mapping[choice]=j;return true;}
  }
  return false;
 }
 bool find(bool exact){
  Graph dom{};for(int i=0;i<k;i++)for(int j=0;j<n;j++)if(exact?cardinal(p[i])==cardinal(g[j]):cardinal(p[i])<=cardinal(g[j]))dom[i]|=bit(j);
  if(!dfs(bit(k)-1,bit(n)-1,dom))return false;
  U used=0;
  for(int i=0;i<k;i++){
   int v=mapping[i];assert(v>=0&&v<n&&!(used&bit(v)));used|=bit(v);
   for(int j=0;j<i;j++){
    bool x=p[i]&bit(j),y=g[v]&bit(mapping[j]);assert(exact?x==y:!x||y);
   }
  }
  return true;
 }
};
uint64_t mix(uint64_t x){x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);}
uint64_t bucket(const Graph &g,int n){
 array<uint64_t,12> c{},d{};
 for(int i=0;i<n;i++)c[i]=mix(1+cardinal(g[i]));
 for(int step=0;step<2;step++){
  for(int i=0;i<n;i++){
   uint64_t x=17*c[i];for(U s=g[i];s;s&=s-1)x+=c[first(s)];
   d[i]=mix(x);
  }c.swap(d);
 }
 uint64_t key=0;for(int i=0;i<n;i++)key+=mix(c[i]);return key;
}
void target(vector<Pattern>& patterns,Graph holes){
 Graph packed{};vector<int> nonisolated;
 for(int i=0;i<12;i++)if(holes[i])nonisolated.push_back(i);
 int k=nonisolated.size();
 for(int i=0;i<k;i++)for(int j=0;j<k;j++)if(holes[nonisolated[i]]&bit(nonisolated[j]))packed[i]|=bit(j);
 patterns.push_back({k,packed});
}
int main(int argc,char**argv){
 assert(argc==3);int cap=stoi(argv[1]);ifstream input(argv[2]);assert(input);
 vector<Pattern> patterns;int k;
 while(input>>k){Graph p{};for(int i=0;i<k;i++){unsigned z;input>>z;assert(input&&z<bit(k));p[i]=z;}
  for(int i=0;i<k;i++)for(int j=0;j<k;j++)assert((i!=j||!(p[i]&bit(i)))&&bool(p[i]&bit(j))==bool(p[j]&bit(i)));
  target(patterns,p);
 }
 vector<Graph> previous(1);
 for(int n=2;n<=12;n++){
  vector<Graph> children;unordered_map<uint64_t,vector<int>> groups;
  uint64_t iso=0,placed=0,memo=0,testing=0;int r=12-n;
  for(const auto& p:previous){
   int m=0;for(int i=0;i<n-1;i++)m+=cardinal(p[i]);m/=2;
   vector<U> forbidden;
   for(U s=0;s<bit(n-1);s++){
    int d=cardinal(s),edges=m+d;if(edges+r*d>cap||d+r<2)continue;
    Graph g=p;g[n-1]=s;int deficit=max(0,2-d);bool possible=true;
    for(int i=0;i<n-1;i++){
     if(s&bit(i))g[i]|=bit(n-1);
     int a=cardinal(g[i]);
     if(a>d||a+r<2){possible=false;break;}
     deficit+=max(0,2-a);
    }
    if(!possible||deficit>cap-edges||deficit+2*r>2*(cap-edges))continue;
    testing++;
    bool done=false;
    for(U f:forbidden)if(!(f&s)){done=true;memo++;break;}
    if(done)continue;
    Graph complement{};for(int i=0;i<n;i++)complement[i]=(bit(n)-1)&~(g[i]|bit(i));
    for(const auto& h:patterns){
     if(h.n>n)continue;Search map{h.n,n,h.rows,complement};
     if(!map.find(false))continue;
     U f=0;
     for(int a=0;a<h.n;a++)if(map.mapping[a]==n-1)
      for(int b=0;b<h.n;b++)if(h.rows[a]&bit(b))f|=bit(map.mapping[b]);
     assert(!(f&s));forbidden.push_back(f);done=true;placed++;break;
    }
    if(done)continue;
    auto& candidates=groups[bucket(g,n)];
    for(int j:candidates){Search map{n,n,g,children[j]};if(map.find(true)){done=true;iso++;break;}}
    if(!done){candidates.push_back(children.size());children.push_back(g);}
   }
  }
  cout<<"n "<<n<<" parents "<<previous.size()<<" extensions "<<testing<<" maps "<<placed<<" reused "<<memo<<" isomorphisms "<<iso<<" children "<<children.size()<<endl;
  if(n==12)for(const auto& g:children){cout<<"residual";for(auto z:g)cout<<' '<<z;cout<<'\n';}
  previous.swap(children);
 }
}
