// U7 v1.6: fast reference with CRT masks, persistent wheel phases, optional Newton boundary.
#define DNWS_LIBRARY_ONLY
#include "dnws_projection.cpp"
#include <fstream>
#include <limits>
#include <cassert>
struct Cursor210 {U j; unsigned p,t; std::array<unsigned,49> off; std::array<uint8_t,48> clear;};
struct Cursor {U j; unsigned p,t; std::array<unsigned,8> off; std::array<uint8_t,8> clear;};
// Padding periodic masks lets every segment use contiguous vector loads, even across a phase wrap.
struct PhaseMasks {unsigned segment,groups; std::vector<std::vector<uint8_t>> data; PhaseMasks(unsigned s,unsigned g):segment(s),groups(g){if(!s||g<1||g>9)throw std::invalid_argument("segment/groups");for(unsigned k=0;k<g;k++){const auto& m=tab.masks[k];std::vector<uint8_t> v(m.size()+s);for(size_t i=0;i<v.size();i++)v[i]=m[i%m.size()];data.push_back(std::move(v));}}};
void phase_init(uint8_t* a,unsigned len,U base,const PhaseMasks& pm){const uint8_t* ptr[9];for(unsigned g=0;g<pm.groups;g++)ptr[g]=pm.data[g].data()+base%tab.masks[g].size();unsigned i=0;for(;i+64<=len;i+=64){auto v=_mm512_loadu_si512(ptr[0]+i);for(unsigned g=1;g<pm.groups;g++)v=_mm512_and_si512(v,_mm512_loadu_si512(ptr[g]+i));_mm512_storeu_si512(a+i,v);}for(;i<len;i++){unsigned v=255;for(unsigned g=0;g<pm.groups;g++)v&=ptr[g][i];a[i]=v;}}
struct FastResult {V primes; U count=0;std::vector<uint8_t> boundary;};
// Output = 0 count, 1 primes, 2 primes + Newton packets. All inclusive limits.
FastResult fast(U n,const PhaseMasks& pm,int output=1,bool simd_out=false,bool skip7=false,bool recompute=false,bool sequential_init=false,bool direct_output=false){FastResult z;auto& out=z.primes;const U size=n/30+1; unsigned segment=pm.segment;unsigned cutoff[]={5,17,29,41,47,59,67,73,83,97};unsigned cp=cutoff[pm.groups];auto ps=baseline::small_primes(std::sqrt(n));std::vector<Cursor> cur;for(unsigned p:ps)if(p>cp){unsigned pr=tab.lane[p%30];Cursor c{};c.p=p;c.t=pr;c.j=U(p)*p/30;for(unsigned t=0;t<8;t++){c.off[t]=p/30*(R[t]-1)+tab.carry[pr][t]-tab.carry[pr][0];c.clear[t]=tab.clear[pr][t];}cur.push_back(c);}
 std::vector<Cursor210> cur210; if(skip7){std::vector<unsigned> res;for(unsigned r=1;r<210;r++)if(std::gcd(r,210u)==1)res.push_back(r);assert(res.size()==48);for(const auto& c:cur){Cursor210 v{};v.p=c.p;v.j=U(c.p)*c.p/30;v.t=std::find(res.begin(),res.end(),c.p%210)-res.begin();assert(v.t<48);for(unsigned t=0;t<48;t++){v.off[t]=U(v.p)*res[t]/30-v.p/30;v.clear[t]=~(1u<<tab.lane[(U(v.p)*res[t])%30]);}v.off[48]=7*v.p;cur210.push_back(v);}}
 if(output)out.reserve(n>100?size_t(1.13*n/std::log(double(n))):32);if(output==2)z.boundary.reserve(size);for(unsigned p:{2,3,5})if(p<=n){z.count++;if(output)out.push_back(p);}std::vector<uint8_t> a(segment);std::unique_ptr<uint32_t[]> tmp(simd_out&&output&&!direct_output?new uint32_t[8*segment]:nullptr);const auto offsets=_mm512_setr_epi32(1,7,11,13,17,19,23,29,31,37,41,43,47,49,53,59);
 for(U base=0;base<size;base+=segment){unsigned len=std::min<U>(segment,size-base);U end=base+len;if(!sequential_init)phase_init(a.data(),len,base,pm);else{for(unsigned g=0;g<pm.groups;g++){auto& mask=tab.masks[g];U phase=base%mask.size();unsigned i=0;while(i<len){unsigned k=std::min<U>(len-i,mask.size()-phase);if(g==0)memcpy(a.data()+i,mask.data()+phase,k);else for(unsigned j=0;j<k;j++)a[i+j]&=mask[phase+j];i+=k;phase=0;}}}
 if(skip7){for(auto& c:cur210){if(U(c.p)*c.p>=end*30)break;U j=c.j;unsigned t=c.t;const auto& f=c.off;const auto& b=c.clear;if(j>=end)continue;
  while((t&7)&&j<end){a[j-base]&=b[t];j+=f[t+1]-f[t];if(++t==48)t=0;}
  while(j<end){if(j+f[t+7]-f[t]>=end)break;U r=j-base-f[t];a[r+f[t]]&=b[t];a[r+f[t+1]]&=b[t+1];a[r+f[t+2]]&=b[t+2];a[r+f[t+3]]&=b[t+3];a[r+f[t+4]]&=b[t+4];a[r+f[t+5]]&=b[t+5];a[r+f[t+6]]&=b[t+6];a[r+f[t+7]]&=b[t+7];j+=f[t+8]-f[t];t+=8;if(t==48)t=0;}
  while(j<end){a[j-base]&=b[t];j+=f[t+1]-f[t];if(++t==48)t=0;}c.j=j;c.t=t;
 }}else for(auto& c:cur){if(U(c.p)*c.p>=end*30)break;U j=c.j;unsigned t=c.t;
  if(recompute){U q=std::max<U>(c.p,(30*base+c.p-1)/c.p);unsigned rem=q%30;t=tab.next[rem];q=q-rem+R[t];if(R[t]<rem)q+=30;j=U(c.p)*q/30;}const auto& f=c.off;const auto& b=c.clear;unsigned p=c.p;
  if(j>=end)continue;
  // Prefix until the next complete wheel cycle.
  while(t&&j<end){a[j-base]&=b[t];j+=(t==7?p-f[7]:f[t+1]-f[t]);t=(t+1)&7;}
  if(t==0&&j<end){U r=j-base;while(r+f[7]<len){a[r]&=b[0];a[r+f[1]]&=b[1];a[r+f[2]]&=b[2];a[r+f[3]]&=b[3];a[r+f[4]]&=b[4];a[r+f[5]]&=b[5];a[r+f[6]]&=b[6];a[r+f[7]]&=b[7];r+=p;}j=base+r;
  while(j<end){a[j-base]&=b[t];j+=(t==7?p-f[7]:f[t+1]-f[t]);t=(t+1)&7;}}
  c.j=j;c.t=t;
 }
 if(base==0)a[0]&=~1u;{for(unsigned p:{7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97})if(p<=cp&&p/30>=base&&p/30<end)a[p/30-base]|=1u<<tab.lane[p%30];}
 if(end==size)for(unsigned b=0;b<8;b++)if(30*(size-1)+R[b]>n)a[len-1]&=~(1u<<b);
 if(output==2){size_t pos=z.boundary.size();z.boundary.insert(z.boundary.end(),a.begin(),a.begin()+len);nt.transform(z.boundary.data()+pos,len,false);}
 if(!output){unsigned i=0;for(;i+64<=len;i+=64){auto v=_mm512_loadu_si512(a.data()+i);auto c=_mm512_popcnt_epi64(v);z.count+=_mm512_reduce_add_epi64(c);}for(;i<len;i++)z.count+=std::popcount(a[i]);continue;}
 if(simd_out){unsigned pos=0,i=0;size_t outpos=out.size();unsigned expected=0;uint32_t* target=tmp.get();if(direct_output){for(;i+64<=len;i+=64){auto v=_mm512_loadu_si512(a.data()+i);expected+=_mm512_reduce_add_epi64(_mm512_popcnt_epi64(v));}for(;i<len;i++)expected+=std::popcount(a[i]);out.resize(outpos+expected);target=out.data()+outpos;i=0;}for(;i+2<=len;i+=2){uint16_t bits;memcpy(&bits,a.data()+i,2);if(bits){auto vals=_mm512_add_epi32(_mm512_set1_epi32(uint32_t(30*(base+i))),offsets);_mm512_mask_compressstoreu_epi32(target+pos,bits,vals);pos+=std::popcount(bits);}}if(i<len){unsigned x=a[i];while(x){unsigned b=std::countr_zero(x);target[pos++]=30*(base+i)+R[b];x&=x-1;}}if(direct_output){if(pos!=expected)throw std::runtime_error("count/output mismatch");}else out.insert(out.end(),target,target+pos);continue;}
 unsigned i=0;for(;i+8<=len;i+=8){U x;memcpy(&x,a.data()+i,8);while(x){unsigned b=std::countr_zero(x);out.push_back(30*(base+i+b/8)+R[b%8]);x&=x-1;}}for(;i<len;i++){unsigned x=a[i];while(x){unsigned b=std::countr_zero(x);out.push_back(30*(base+i)+R[b]);x&=x-1;}}
 }
 if(output)z.count=out.size();return z;
}
V reference_simple(U n){std::vector<bool> a(n+1,true);a[0]=a[1]=false;for(U p=2;p<=n/p;p++)if(a[p])for(U i=p*p;i<=n;i+=p)a[i]=false;V out;for(U i=2;i<=n;i++)if(a[i])out.push_back(i);return out;}
