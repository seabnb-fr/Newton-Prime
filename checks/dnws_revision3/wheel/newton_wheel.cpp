#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <numeric>
#include <memory>
#include "../../u7_portability.h"
#include <stdexcept>
#include <vector>
namespace baseline {
#include "wheel_baseline.inc"
}
using U=uint64_t; using V=std::vector<uint32_t>; using Clock=std::chrono::steady_clock;
constexpr unsigned R[8]={1,7,11,13,17,19,23,29}, G[8]={6,4,2,4,2,4,6,2};
struct Table { unsigned next[30],lane[30]; uint8_t clear[8][8]; unsigned carry[8][8]; std::vector<std::vector<uint8_t>> masks; Table(){
 for(unsigned i=0;i<30;i++){unsigned j=0;while(j<8&&R[j]<i)++j;next[i]=j==8?0:j;lane[i]=8;}for(unsigned j=0;j<8;j++)lane[R[j]]=j;
 for(unsigned a=0;a<8;a++)for(unsigned b=0;b<8;b++){clear[a][b]=~(1u<<lane[(R[a]*R[b])%30]);carry[a][b]=(R[a]*R[b])/30;}
 for(auto group: {std::vector<unsigned>{7,11,13,17}, {19,23,29}, {31,37,41}, {43,47}, {53,59}, {61,67}, {71,73}, {79,83}, {89,97}}){unsigned w=1;for(auto p:group)w*=p;std::vector<uint8_t> v(w,255);for(auto p:group){for(unsigned j=0;j<8;j++){unsigned k=0;while((30*k+R[j])%p)++k;for(;k<w;k+=p)v[k]&=~(1u<<j);}}masks.push_back(std::move(v));}
 }};
static const Table tab;
// A 30-cell wheel packet has eight surviving odd positions within a 16-cell
// dyadic block: j=(r-1)/2. Select eight independent low-degree Newton rows.
struct Newton {
 std::array<unsigned,8> rows{}; std::array<uint8_t,256> encode{},decode{};
 U matrix=0,inverse=0;
 Newton(){unsigned basis[8]={}, rank=0;std::array<unsigned,16> order{};std::iota(order.begin(),order.end(),0);std::stable_sort(order.begin(),order.end(),[](auto a,auto b){return std::popcount(a)>std::popcount(b);});
 for(unsigned k:order){unsigned x=0;for(unsigned j=0;j<8;j++)if((((R[j]-1)/2)&k)==(R[j]-1)/2)x|=1u<<j;unsigned y=x;while(y){unsigned b=31-std::countl_zero(y);if(basis[b])y^=basis[b];else{basis[b]=y;rows[rank++]=k;break;}}if(rank==8)break;}
 if(rank!=8)throw std::runtime_error("Newton rank");
 for(unsigned x=0;x<256;x++){unsigned y=0;for(unsigned i=0;i<8;i++){unsigned a=0;for(unsigned j=0;j<8;j++)if((((R[j]-1)/2)&rows[i])==(R[j]-1)/2)a^=(x>>j)&1;y|=a<<i;}encode[x]=y;decode[y]=x;}
 for(unsigned i=0;i<8;i++){unsigned a=0,b=0;for(unsigned j=0;j<8;j++){a|=((encode[1u<<j]>>i)&1)<<j;b|=((decode[1u<<j]>>i)&1)<<j;}matrix|=U(a)<<(8*(7-i));inverse|=U(b)<<(8*(7-i));}
 for(unsigned x=0;x<256;x++)if(decode[encode[x]]!=x)throw std::runtime_error("Newton inversion");
 }
 void transform(uint8_t* a,unsigned n,bool inv)const{auto mat=_mm512_set1_epi64(inv?inverse:matrix);unsigned i=0;for(;i+64<=n;i+=64){auto v=_mm512_loadu_si512(a+i);v=_mm512_gf2p8affine_epi64_epi8(v,mat,0);_mm512_storeu_si512(a+i,v);}auto&lut=inv?decode:encode;for(;i<n;i++)a[i]=lut[a[i]];}
};
static const Newton nt;

V compressed(U n,unsigned segment=32768,unsigned groups=3, bool roundtrip=false, std::vector<uint8_t>* boundary=nullptr, bool simd_out=false){
 const U size=n/30+1; auto ps=baseline::small_primes(std::sqrt(n));V out;out.reserve(n>100?size_t(1.13*n/std::log(double(n))):32);for(unsigned p:{2,3,5})if(p<=n)out.push_back(p);
 std::vector<uint8_t> a(segment);std::unique_ptr<uint32_t[]> tmp(simd_out?new uint32_t[8*segment]:nullptr); unsigned cutoff[]={5,17,29,41,47,59,67,73,83,97};
 for(U base=0;base<size;base+=segment){unsigned len=std::min<U>(segment,size-base);if(groups){auto &m=tab.masks[0];U phase=base%m.size();unsigned i=0;while(i<len){unsigned k=std::min<U>(len-i,m.size()-phase);memcpy(a.data()+i,m.data()+phase,k);i+=k;phase=0;}}else memset(a.data(),255,len);
 for(unsigned g=1;g<groups;g++){auto&m=tab.masks[g];U phase=base%m.size();unsigned i=0;while(i<len){unsigned k=std::min<U>(len-i,m.size()-phase);for(unsigned j=0;j<k;j++)a[i+j]&=m[phase+j];i+=k;phase=0;}}
 U low=30*base, high=30*(base+len);
 for(U p:ps){if(p<=cutoff[groups])continue;if(p*p>=high)break;
 U q=std::max(p,(low+p-1)/p);unsigned t=tab.next[q%30];U rem=q%30; q=q-rem+R[t];if(R[t]<rem)q+=30;
 unsigned pr=tab.lane[p%30];
 while(t && p*q<high){a[p*q/30-base]&=tab.clear[pr][t];q+=G[t];t=(t+1)&7;}
 if(p*q>=high)continue;
 U j=p*q/30-base; U k=p/30;
 U off[8];for(unsigned b=0;b<8;b++)off[b]=k*(R[b]-1)+tab.carry[pr][b]-tab.carry[pr][0];
 const uint8_t* c=tab.clear[pr];
 while(j+off[7]<len){a[j]&=c[0];a[j+off[1]]&=c[1];a[j+off[2]]&=c[2];a[j+off[3]]&=c[3];a[j+off[4]]&=c[4];a[j+off[5]]&=c[5];a[j+off[6]]&=c[6];a[j+off[7]]&=c[7];j+=p;}
 for(unsigned b=0;b<8&&j+off[b]<len;b++)a[j+off[b]]&=c[b];
 }
 if(base==0){a[0]&=~1u;for(unsigned p:{7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97})if(p<=cutoff[groups]&&p<high)a[p/30]|=1u<<tab.lane[p%30];}
 // Zero out padding before boundary encoding; no spurious primes above n.
 if(base+len==size){for(unsigned b=0;b<8;b++)if(30*(size-1)+R[b]>n)a[len-1]&=~(1u<<b);}
 if(roundtrip||boundary){nt.transform(a.data(),len,false);if(boundary)boundary->insert(boundary->end(),a.begin(),a.begin()+len);nt.transform(a.data(),len,true);}
 if(simd_out){
  const auto offsets=_mm512_setr_epi32(1,7,11,13,17,19,23,29,31,37,41,43,47,49,53,59);unsigned pos=0,i=0;
  for(;i+2<=len;i+=2){uint16_t bits;memcpy(&bits,a.data()+i,2);if(bits){auto vals=_mm512_add_epi32(_mm512_set1_epi32(uint32_t(30*(base+i))),offsets);_mm512_mask_compressstoreu_epi32(tmp.get()+pos,bits,vals);pos+=std::popcount(bits);}}
  if(i<len){unsigned x=a[i];while(x){unsigned b=std::countr_zero(x);tmp[pos++]=30*(base+i)+R[b];x&=x-1;}}
  out.insert(out.end(),tmp.get(),tmp.get()+pos);continue;
 }
 unsigned i=0;for(;i+8<=len;i+=8){U x;memcpy(&x,a.data()+i,8);while(x){unsigned b=std::countr_zero(x);U p=30*(base+i+b/8)+R[b%8];if(p<=n)out.push_back(p);x&=x-1;}}
 for(;i<len;i++){unsigned x=a[i];while(x){unsigned b=std::countr_zero(x);U p=30*(base+i)+R[b];if(p<=n)out.push_back(p);x&=x-1;}}
 }return out;
}
V base_reserve(U n){auto a=baseline::packed_sieve(n,true);V out;out.reserve(n>100?size_t(1.13*n/std::log(double(n))):32);if(n>=2)out.push_back(2);U m=baseline::oddlen(n);for(U i=0;i<(m+63)/64;++i){U x=a[i];while(x){U j=64*i+std::countr_zero(x);if(j<m)out.push_back(2*j+1);x&=x-1;}}return out;}
V base_simd(U n){auto a=baseline::packed_sieve(n,true);V out;out.reserve(n>100?size_t(1.13*n/std::log(double(n))):32);if(n>=2)out.push_back(2);constexpr unsigned S=4096;std::unique_ptr<uint32_t[]> tmp(new uint32_t[64*S]);const auto off=_mm512_setr_epi32(1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31);U words=(baseline::oddlen(n)+63)/64;for(U base=0;base<words;base+=S){unsigned pos=0;for(U i=base;i<std::min<U>(base+S,words);i++){U x=a[i];for(unsigned j=0;j<4;j++){uint16_t b=x>>(j*16);if(b){auto val=_mm512_add_epi32(_mm512_set1_epi32(uint32_t(128*i+32*j)),off);_mm512_mask_compressstoreu_epi32(tmp.get()+pos,b,val);pos+=std::popcount(b);}}}out.insert(out.end(),tmp.get(),tmp.get()+pos);}return out;}
int main(int argc,char**argv){
 // Exhaustive checks for the actual vectorized Newton maps, and small prime lists.
 std::array<uint8_t,256> a{};std::iota(a.begin(),a.end(),0);nt.transform(a.data(),256,false);if(a!=nt.encode)throw std::runtime_error("SIMD encode");nt.transform(a.data(),256,true);for(unsigned i=0;i<256;i++)if(a[i]!=i)throw std::runtime_error("SIMD decode");
 std::cerr<<"Newton rows:";for(auto k:nt.rows)std::cerr<<" "<<k;std::cerr<<"\n";
 for(U n=2;n<1500;n++){if(compressed(n,32768,3,true,nullptr,true)!=baseline::byte_sieve(n))throw std::runtime_error("small mismatch "+std::to_string(n));}
 std::cout<<"N,primes,original_wheel_ms,reserved_wheel_ms,compressed_ms,newton_roundtrip_ms,newton_simd_ms,old_wheel_simd_ms\n";
 for(int i=1;i<argc;i++){U n=std::stoull(argv[i]);if(n<2||n>1000000000)throw std::runtime_error("benchmark bounds 2..1e9");auto ref=baseline::byte_sieve(n);std::array<std::vector<double>,6> ts; // rotate order across repetitions
 const int reps=n>=500000000?5:9; const int methods=n>=500000000?4:6; for(int rep=0;rep<reps;rep++)for(int k=0;k<methods;k++){int method=(rep+k)%methods;auto start=Clock::now();auto v=method==0?baseline::enumerate(baseline::packed_sieve(n,true),n):method==1?base_reserve(n):method==5?base_simd(n):compressed(n,32768,3,method>=3,nullptr,method==4);auto end=Clock::now();if(v!=ref)throw std::runtime_error("large mismatch "+std::to_string(n));ts[method].push_back(std::chrono::duration<double,std::milli>(end-start).count());}
 std::cout<<n<<","<<ref.size();for(auto& t:ts){std::sort(t.begin(),t.end());std::cout<<",";if(!t.empty())std::cout<<t[t.size()/2];}std::cout<<"\n"<<std::flush;
 }
return 0;
}