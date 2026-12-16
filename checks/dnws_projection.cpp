// U7 v1.3: recovered DNWS plus a genuine encoded-state projection variant.
#define main dnws_rev3_main
#include "dnws_revision3/wheel/newton_wheel.cpp"
#undef main
#include <iomanip>
#ifdef HAVE_PRIMESIEVE
#include <primesieve.hpp>
#endif
struct Projection {
 uint8_t erase[8][256],set[8][256],clear[8][8][256];
 Projection(){for(unsigned b=0;b<8;b++)for(unsigned c=0;c<256;c++){
 erase[b][c]=nt.encode[nt.decode[c]&~(1u<<b)];set[b][c]=nt.encode[nt.decode[c]|(1u<<b)];}
 for(unsigned a=0;a<8;a++)for(unsigned b=0;b<8;b++)for(unsigned c=0;c<256;c++)clear[a][b][c]=nt.encode[nt.decode[c]&tab.clear[a][b]];}
};
static const Projection proj;
template<bool Encoded> V projected(U n,unsigned segment=32768,unsigned groups=3, bool roundtrip=false, std::vector<uint8_t>* boundary=nullptr, bool boundary_only=false,const V* known=nullptr){
 const U size=n/30+1; auto ps=known?*known:baseline::small_primes(std::sqrt(n));V out;if(!boundary_only)out.reserve(n>100?size_t(1.13*n/std::log(double(n))):32);for(unsigned p:{2,3,5})if(p<=n)out.push_back(p);
 std::vector<uint8_t> a(segment); unsigned cutoff[]={5,17,29,41,47,59,67,73,83,97};
 for(U base=0;base<size;base+=segment){unsigned len=std::min<U>(segment,size-base);if(groups){auto &m=tab.masks[0];U phase=base%m.size();unsigned i=0;while(i<len){unsigned k=std::min<U>(len-i,m.size()-phase);memcpy(a.data()+i,m.data()+phase,k);i+=k;phase=0;}}else memset(a.data(),255,len);
 for(unsigned g=1;g<groups;g++){auto&m=tab.masks[g];U phase=base%m.size();unsigned i=0;while(i<len){unsigned k=std::min<U>(len-i,m.size()-phase);for(unsigned j=0;j<k;j++)a[i+j]&=m[phase+j];i+=k;phase=0;}}
 if constexpr(Encoded) nt.transform(a.data(),len,false);
 U low=30*base, high=30*(base+len);
 for(U p:ps){if(p<=cutoff[groups])continue;if(p*p>=high)break;
 U q=std::max(p,(low+p-1)/p);unsigned t=tab.next[q%30];U rem=q%30; q=q-rem+R[t];if(R[t]<rem)q+=30;
 unsigned pr=tab.lane[p%30];
 auto clear=[&](U j,unsigned b){if constexpr(Encoded) a[j]=proj.clear[pr][b][a[j]];else a[j]&=tab.clear[pr][b];};
 while(t && p*q<high){clear(p*q/30-base,t);q+=G[t];t=(t+1)&7;}
 if(p*q>=high)continue;
 U j=p*q/30-base; U k=p/30;
 U off[8];for(unsigned b=0;b<8;b++)off[b]=k*(R[b]-1)+tab.carry[pr][b]-tab.carry[pr][0];

 while(j+off[7]<len){clear(j,0);clear(j+off[1],1);clear(j+off[2],2);clear(j+off[3],3);clear(j+off[4],4);clear(j+off[5],5);clear(j+off[6],6);clear(j+off[7],7);j+=p;}
 for(unsigned b=0;b<8&&j+off[b]<len;b++)clear(j+off[b],b);
 }
 if(base==0){if constexpr(Encoded) a[0]=proj.erase[0][a[0]];else a[0]&=~1u;for(unsigned p:{7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97})if(p<=cutoff[groups]&&p<high){if constexpr(Encoded) a[p/30]=proj.set[tab.lane[p%30]][a[p/30]];else a[p/30]|=1u<<tab.lane[p%30];}}
 // Zero out padding before boundary encoding; no spurious primes above n.
 if(base+len==size){for(unsigned b=0;b<8;b++)if(30*(size-1)+R[b]>n){if constexpr(Encoded) a[len-1]=proj.erase[b][a[len-1]];else a[len-1]&=~(1u<<b);}}
 if constexpr(!Encoded) {if(roundtrip||boundary)nt.transform(a.data(),len,false);}
 if(boundary)boundary->insert(boundary->end(),a.begin(),a.begin()+len);
 if(boundary_only)continue;
 if(Encoded||roundtrip||boundary)nt.transform(a.data(),len,true);
 unsigned i=0;for(;i+8<=len;i+=8){U x;memcpy(&x,a.data()+i,8);while(x){unsigned b=std::countr_zero(x);U p=30*(base+i+b/8)+R[b%8];if(p<=n)out.push_back(p);x&=x-1;}}
 for(;i<len;i++){unsigned x=a[i];while(x){unsigned b=std::countr_zero(x);U p=30*(base+i)+R[b];if(p<=n)out.push_back(p);x&=x-1;}}
 }return out;
}

// 30-packets are not aligned to the global dyadic index. Decode and scatter
// each 15-odd-index packet to its true offset, then apply the packed transform.
baseline::V global_odd(const std::vector<uint8_t>& s,U n){
 auto a=baseline::alloc(n); for(U q=0;q<s.size();q++){
 unsigned v=nt.decode[s[q]];while(v){unsigned b=std::countr_zero(v);U j=15*q+(R[b]-1)/2;
 if(2*j+1<=n)a[j/64]|=U(1)<<(j%64);v&=v-1;}}
 for(U p:{3,5})if(p<=n)a[(p/2)/64]|=U(1)<<((p/2)%64);
 return a;
}
// Self-contained recursion: the only seed is {2,3,5}. The constant presieve
// masks through 41 are the fixed wheel data, not a primality oracle for input.
// Derive the seed for all dynamic marking recursively from smaller limits.
V recursive_dnws(U n){if(n<=5){V v;for(unsigned p:{2,3,5})if(p<=n)v.push_back(p);return v;}
 U r=std::sqrt(n);while((r+1)*(r+1)<=n)++r;while(r*r>n)--r;
 auto small=recursive_dnws(r);return projected<true>(n,32768,3,false,nullptr,false,&small);}
baseline::V global_odd_deposit(const std::vector<uint8_t>& s,U n){
 auto a=baseline::alloc(n);constexpr U mask=(1ULL<<0)|(1ULL<<3)|(1ULL<<5)|(1ULL<<6)|(1ULL<<8)|(1ULL<<9)|(1ULL<<11)|(1ULL<<14);
 for(U q=0;q<s.size();q++){U x=_pdep_u64(nt.decode[s[q]],mask),j=15*q,w=j/64,b=j%64;
 if(w<a.size())a[w]|=x<<b;
 if(b>49&&w+1<a.size())a[w+1]|=x>>(64-b);}
 for(U p:{3,5})if(p<=n)a[(p/2)/64]|=U(1)<<((p/2)%64);return a;
}
void verify_projection(){
 std::array<uint8_t,256> check{};std::iota(check.begin(),check.end(),0);nt.transform(check.data(),256,false);if(check!=nt.encode)throw std::runtime_error("GFNI encode mismatch");nt.transform(check.data(),256,true);for(unsigned j=0;j<256;j++)if(check[j]!=j)throw std::runtime_error("GFNI decode mismatch");
 for(unsigned c=0;c<256;c++)for(unsigned j=0;j<8;j++){
 unsigned d=proj.erase[j][c];if(nt.decode[d]!=(nt.decode[c]&~(1u<<j)))throw std::runtime_error("erasure invariant");if(proj.erase[j][d]!=d)throw std::runtime_error("idempotence");
 for(unsigned k=0;k<8;k++)if(proj.erase[j][proj.erase[k][c]]!=proj.erase[k][d])throw std::runtime_error("commutation");}
 for(U n=2;n<1500;n++){auto ref=baseline::byte_sieve(n);std::vector<uint8_t> a,b;
 if(projected<true>(n,32768,3,false,&a)!=ref||projected<false>(n,32768,3,true,&b)!=ref||a!=b||recursive_dnws(n)!=ref||global_odd(a,n)!=global_odd_deposit(a,n))throw std::runtime_error("projection mismatch");}
}
#ifndef DNWS_LIBRARY_ONLY
int main(int argc,char**argv){
 verify_projection();std::cerr<<"All 256 states, 8 idempotents, 64 ordered pairs and 1498 limits verified\n";
 const char* names[]={"old_reserved","wheel_only","dnws_roundtrip","encoded_projection","matched_wheel","recursive_dnws","primesieve"};
#ifdef HAVE_PRIMESIEVE
 primesieve::set_num_threads(1);const int methods=7;
#else
 const int methods=6;std::cerr<<"Official primesieve unavailable; local comparison only\n";
#endif
 std::cout<<"N,primes,rep,method,ms\n"<<std::setprecision(10);
 for(int i=1;i<argc;i++){U n=std::stoull(argv[i]);if(n<2||n>1000000000)throw std::runtime_error("limit");
 auto ref=baseline::byte_sieve(n);auto run=[&](int m)->V{switch(m){case 0:return base_reserve(n);case 1:return compressed(n,32768,3,false);case 2:return compressed(n,32768,3,true);case 3:return projected<true>(n);case 4:return projected<false>(n);case 5:return recursive_dnws(n);
#ifdef HAVE_PRIMESIEVE
 case 6:{V v;v.reserve(n>100?size_t(1.13*n/std::log(double(n))):32);primesieve::generate_primes(n,&v);return v;}
#endif
 default:throw std::runtime_error("method");}};
 for(int m=0;m<methods;m++)if(run(m)!=ref)throw std::runtime_error("warmup mismatch");
 int reps=n>=500000000?3:7;for(int r=0;r<reps;r++)for(int j=0;j<methods;j++){int m=(r+j)%methods;auto t0=Clock::now();auto v=run(m);auto t1=Clock::now();if(v!=ref)throw std::runtime_error("list mismatch");std::cout<<n<<','<<v.size()<<','<<r<<','<<names[m]<<','<<std::chrono::duration<double,std::milli>(t1-t0).count()<<'\n'<<std::flush;}
 // Global boundary test: all packet states, full packed support, round-trip.
 std::vector<uint8_t> s,t;projected<true>(n,32768,3,false,&s,true);projected<false>(n,32768,3,false,&t,true);if(s!=t)throw std::runtime_error("packet mismatch");auto t0=Clock::now();auto a=global_odd(s,n);auto t1=Clock::now();auto deposited=global_odd_deposit(s,n);auto t2=Clock::now();if(a!=deposited)throw std::runtime_error("deposit mismatch");std::cerr<<"N="<<n<<" scatter_ms="<<std::chrono::duration<double,std::milli>(t1-t0).count()<<" deposit_ms="<<std::chrono::duration<double,std::milli>(t2-t1).count()<<'\n';deposited.clear();auto refbits=baseline::alloc(n);for(U p:ref)if(p!=2)refbits[(p/2)/64]|=U(1)<<((p/2)%64);if(a!=refbits)throw std::runtime_error("global indicator mismatch");baseline::lucas(a);baseline::lucas(refbits);if(a!=refbits)throw std::runtime_error("boundary mismatch");U w=0;for(auto x:a)w+=std::popcount(x);baseline::lucas(a);if(baseline::enumerate(a,n)!=ref)throw std::runtime_error("global inversion mismatch");std::cerr<<"N="<<n<<" packets="<<s.size()<<" padded odd length="<<64*a.size()<<" odd Newton weight="<<w<<" global reconstruction verified\n";
 }
}

#endif // DNWS_LIBRARY_ONLY
