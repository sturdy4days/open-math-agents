// Exact integer inner loops for check_interval_heft.py. Input is the spline's knot heights.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

using I = std::int64_t;
using Wide = __int128_t;
constexpr I scale = 1000000000000LL;

I maximum_progression(const std::vector<I>& y, int a, int b) {
    const int cells = int(y.size()) - 1, end = cells*b, step = cells*a;
    I best = 0;
    for (int k = 2; k <= end/step+1; ++k) {
        const int lo = std::max(0, end-k*step), hi = std::min(step, end-(k-1)*step);
        if (lo > hi) continue;
        std::vector<int> starts{lo,hi};
        for (int t = 0; t < k; ++t) {
            for (int z = ((lo+t*step+b-1)/b)*b; z <= hi+t*step; z += b)
                starts.push_back(z-t*step);
        }
        std::sort(starts.begin(),starts.end());
        starts.erase(std::unique(starts.begin(), starts.end()),starts.end());
        for (int x : starts) {
            I total = 0;
            for (int t = 0; t < k; ++t) {
                const int z = x+t*step, j = std::min(cells-1,z/b), r = z-j*b;
                total += (b-r)*y[j] + r*y[j+1];
            }
            best = std::max(best,total);
        }
    }
    return best; // units 1/(D*b)
}

I finite_penalty(const std::vector<I>& y, I denominator, int n) {
    const int cells = int(y.size()) - 1;
    const I units = 2*denominator*cells*n*n;
    std::vector<I> weights(n), prefix(cells+1);
    for (int j=0;j<cells;++j) prefix[j+1]=prefix[j]+y[j]+y[j+1];
    I prev=0;
    for (int i=1;i<=n;++i) {
        int j=std::min(cells-1,cells*i/n), r=cells*i-j*n;
        I next=prefix[j]*n*n+I(2)*y[j]*r*n+(y[j+1]-y[j])*r*r;
        weights[i-1]=next-prev;
        prev=next;
    }
    I penalty=0;
    for (int m=1;m<n;++m) {
        I best=0;
        for (int residue=0;residue<std::min(m,n-m);++residue) {
            I sum=0;
            for (int i=residue;i<n;i+=m) sum+=weights[i];
            best=std::max(best,sum);
        }
        Wide surplus=Wide(best)*m-units;
        if (surplus>0) {
            Wide divisor=Wide(units)*m;
            penalty+=I((surplus*scale+divisor-1)/divisor);
        }
    }
    return penalty; // units 1/scale, every modulus rounded upward
}

int main() {
    int cells,breakpoints;
    I denominator;
    if (!(std::cin>>cells>>denominator>>breakpoints) || cells!=320 || denominator!=100000000) return 1;
    std::vector<I> y(cells+1);
    for (I& value:y) if (!(std::cin>>value) || value<0 || value>200000000) return 1;
    for (int i=0;i<breakpoints;++i) {
        int a,b;
        if (!(std::cin>>a>>b) || a<=0 || b>7040 || a>b || 20*a<b) return 1;
        std::cout<<maximum_progression(y,a,b)<<'\n';
    }
    for (int n=2;n<=3000;++n) std::cout<<finite_penalty(y,denominator,n)<<'\n';
}
