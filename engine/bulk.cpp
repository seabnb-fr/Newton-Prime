#include <gmp.h>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <cstring>
// Exact polynomial parity using radix 256^k, with no coefficient carries.
extern "C" void parity_product(const uint8_t* a, size_t n,const uint8_t* b,size_t m,uint8_t* out){
 if(!n||!m)return; size_t len=n+m-1; size_t bound=std::min(n,m); size_t k=1; while(bound>=256){++k;bound>>=8;}
 mpz_t x,y,z;mpz_inits(x,y,z,nullptr);
 std::vector<uint8_t> aa(n*k),bb(m*k),cc(len*k);
 for(size_t i=0;i<n;++i)aa[i*k]=a[i];for(size_t i=0;i<m;++i)bb[i*k]=b[i];
 mpz_import(x,n,-1,k,-1,0,aa.data());mpz_import(y,m,-1,k,-1,0,bb.data());mpz_mul(z,x,y);
 size_t count=0;mpz_export(cc.data(),&count,-1,k,-1,0,z);for(size_t i=0;i<len;++i)out[i]=cc[i*k]&1;
 mpz_clears(x,y,z,nullptr);
}
constexpr uint32_t P=998244353,G=3;
uint32_t powmod(uint32_t a,uint32_t e){uint64_t r=1,x=a;while(e){if(e&1)r=r*x%P;x=x*x%P;e>>=1;}return r;}
void ntt(std::vector<uint32_t>& a,bool inv){size_t n=a.size();for(size_t i=1,j=0;i<n;++i){size_t bit=n>>1;for(;j&bit;bit>>=1)j^=bit;j^=bit;if(i<j)std::swap(a[i],a[j]);}for(size_t l=2;l<=n;l<<=1){uint32_t root=powmod(G,(P-1)/l);if(inv)root=powmod(root,P-2);for(size_t i=0;i<n;i+=l){uint64_t w=1;for(size_t j=0;j<l/2;++j){uint32_t u=a[i+j],v=w*a[i+j+l/2]%P;a[i+j]=u+v>=P?u+v-P:u+v;a[i+j+l/2]=u>=v?u-v:u+P-v;w=w*root%P;}}}if(inv){uint32_t q=powmod(n,P-2);for(auto& x:a)x=(uint64_t)x*q%P;}}
extern "C" int mod_product(const uint32_t*a,size_t n,const uint32_t*b,size_t m,uint32_t*out,size_t limit){if(!n||!m)return 0;size_t len=n+m-1,N=1;while(N<len)N<<=1;if(N>(1u<<23))return -1;std::vector<uint32_t>x(N),y(N);std::copy(a,a+n,x.begin());std::copy(b,b+m,y.begin());ntt(x,false);ntt(y,false);for(size_t i=0;i<N;++i)x[i]=(uint64_t)x[i]*y[i]%P;ntt(x,true);std::copy(x.begin(),x.begin()+std::min(len,limit),out);return 0;}
// 64x64 -> 128-bit carryless multiply: PCLMULQDQ, PMULL, or a portable loop.
#if !defined(BULK_PORTABLE_CLMUL) && (defined(__x86_64__) || defined(_M_X64))
#include <immintrin.h>
static inline void clmul64(uint64_t a,uint64_t b,uint64_t& lo,uint64_t& hi){
 __m128i z=_mm_clmulepi64_si128(_mm_set_epi64x(0,a),_mm_set_epi64x(0,b),0);
 lo=(uint64_t)_mm_cvtsi128_si64(z);hi=(uint64_t)_mm_extract_epi64(z,1);}
#elif !defined(BULK_PORTABLE_CLMUL) && defined(__aarch64__) && (defined(__ARM_FEATURE_AES) || defined(__ARM_FEATURE_CRYPTO))
#include <arm_neon.h>
static inline void clmul64(uint64_t a,uint64_t b,uint64_t& lo,uint64_t& hi){
 uint64x2_t z=vreinterpretq_u64_p128(vmull_p64((poly64_t)a,(poly64_t)b));
 lo=vgetq_lane_u64(z,0);hi=vgetq_lane_u64(z,1);}
#else
static inline void clmul64(uint64_t a,uint64_t b,uint64_t& lo,uint64_t& hi){
 uint64_t l=0,h=0;for(int k=0;k<64;++k)if((b>>k)&1){l^=a<<k;if(k)h^=a>>(64-k);}lo=l;hi=h;}
#endif
extern "C" int clmul_backend(){
#if !defined(BULK_PORTABLE_CLMUL) && (defined(__x86_64__) || defined(_M_X64))
 return 1;
#elif !defined(BULK_PORTABLE_CLMUL) && defined(__aarch64__) && (defined(__ARM_FEATURE_AES) || defined(__ARM_FEATURE_CRYPTO))
 return 2;
#else
 return 0;
#endif
}
static void gf2product(const uint64_t* a,const uint64_t* b,size_t n,uint64_t* c){
 // The caller supplies n=2^h and a zeroed 2n-word result.
 if(n<=8){for(size_t i=0;i<n;++i)if(a[i])for(size_t j=0;j<n;++j)if(b[j]){
  uint64_t lo,hi;clmul64(a[i],b[j],lo,hi);
  c[i+j]^=lo;c[i+j+1]^=hi;
 }return;}
 size_t h=n/2;std::vector<uint64_t> aa(h),bb(h),middle(n);
 for(size_t i=0;i<h;++i){aa[i]=a[i]^a[h+i];bb[i]=b[i]^b[h+i];}
 gf2product(a,b,h,c);gf2product(a+h,b+h,h,c+n);gf2product(aa.data(),bb.data(),h,middle.data());
 for(size_t i=0;i<n;++i)middle[i]^=c[i]^c[n+i];
 for(size_t i=0;i<n;++i)c[h+i]^=middle[i];
}
static void put(std::vector<uint64_t>& a,size_t b,uint64_t v){a[b/64]^=v<<(b%64);if(b%64)a[b/64+1]^=v>>(64-b%64);}
static uint64_t get(const std::vector<uint64_t>& a,size_t b,unsigned k){uint64_t v=a[b/64]>>(b%64);if(b%64)v|=a[b/64+1]<<(64-b%64);return v&((1ull<<k)-1);}
extern "C" void carryless_product(const uint8_t* a,size_t n,const uint8_t* b,size_t m,uint8_t* out){
 if(!n||!m)return;size_t l=1;while(l*64<std::max(n,m))l*=2;std::vector<uint64_t>x(l),y(l),z(2*l+1);
 for(size_t i=0;i<n;++i)x[i/64]|=uint64_t(a[i]&1)<<(i%64);for(size_t i=0;i<m;++i)y[i/64]|=uint64_t(b[i]&1)<<(i%64);
 gf2product(x.data(),y.data(),l,z.data());for(size_t i=0;i<n+m-1;++i)out[i]=(z[i/64]>>(i%64))&1;
}
extern "C" void field_product(const uint32_t* a,size_t n,const uint32_t*b,size_t m,uint32_t*out,unsigned k,uint32_t f){
 if(!n||!m||k==0||k>30)return;unsigned stride=2*k-1;size_t l=1;while(l*64<std::max(n,m)*stride+64)l*=2;
 std::vector<uint64_t>x(l),y(l),z(2*l+1);for(size_t i=0;i<n;++i)put(x,i*stride,a[i]);for(size_t i=0;i<m;++i)put(y,i*stride,b[i]);
 gf2product(x.data(),y.data(),l,z.data());for(size_t i=0;i<n+m-1;++i){uint64_t v=get(z,i*stride,stride);for(int j=2*k-2;j>=int(k);--j)if((v>>j)&1)v^=uint64_t(f)<<(j-k);out[i]=v;}
}

// Signed shared windows. All endpoints fit int because 2*N+1 < INT_MAX.
// We split the union into chunks to bound the number of live factor lists.
extern "C" int windows(const int* cuts,int nc,const int* ps,int np,
 const int* x,const int* th,int nx,const int* bounds,int nw,int64_t* delta,
 int64_t* stats) {
 try {
  auto f = [&](int v){return int(std::upper_bound(cuts,cuts+nc,v)-cuts);};
  struct Item { int d,e,s; };
  std::vector<Item> ds;
  for(int z=0;z<nw;++z) for(int a=bounds[2*z];a<=bounds[2*z+1];a+=32768){
   int b=std::min(a+32767,bounds[2*z+1]);
   std::vector<std::vector<int>> fac(b-a+1);
   for(int i=0;i<np;++i){
    int p=ps[i];
    for(int m=((a+p-1)/p)*p;m<=b;m+=p)fac[m-a].push_back(p);
   }
   for(int m=a;m<=b;++m){
    ++stats[0];
    int hi=std::lower_bound(x,x+nx,m)-x;
    if(!hi || f(m)-int(fac[m-a].size())>th[hi-1]){++stats[2];continue;}
    ds.clear();ds.push_back({1,0,1});
    for(int p:fac[m-a]){
     int fp=f(p), n=ds.size();
     for(int i=0;i<n;++i){auto u=ds[i];ds.push_back({u.d*p,u.e+fp,-u.s});}
    }
    for(auto u:ds){
     int e=u.e+f(m/u.d);
     if(e>th[hi-1])continue;
     int lo=std::lower_bound(th,th+hi,e)-th;
     delta[lo]+=u.s;delta[hi]-=u.s;++stats[1];
    }
   }
  }
  return 0;
 } catch(...){return -1;}
}
