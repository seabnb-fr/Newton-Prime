// Rerun of the timing experiments of Section S18 of the supplement (Table 18, Figures 22 and 23)
// with the v1.6 kernels in checks/fast_reference_v16.inc. Prints one CSV row per timed run.
// Build: g++ -O3 -march=native -std=c++20 -I <repo>/checks s18_bench.cpp -o s18_bench
#include "u7_portability.h"
#include "fast_reference_v16.inc"
#include <string>
#ifdef __linux__
#include <sched.h>
#endif

static void pin_cpu0(){
#ifdef __linux__
 cpu_set_t s;CPU_ZERO(&s);CPU_SET(0,&s);if(sched_setaffinity(0,sizeof s,&s))throw std::runtime_error("cannot pin to CPU 0");
#endif
}

static std::vector<uint8_t> reference_packets(const V& ref,U n){std::vector<uint8_t> b(n/30+1);for(auto p:ref)if(p>5)b[p/30]|=1u<<tab.lane[p%30];for(auto& x:b)x=nt.encode[x];return b;}

struct Run {V primes;std::vector<uint8_t> packets;};
static const char* enum_names[]={"simple_reference","wheel_only","tuned_wheel_simd","carried_simd","exact_size","tuned_wheel_newton","carried_newton"};
static const char* ablation_names[]={"recompute_sequential","recompute_fused","carry_sequential","carry_fused"};

// Rows of Table 18, in order. The tuned wheel uses the same seven presieve groups (cutoff 73),
// 32 KiB segment and SIMD output as the carried-phase kernel.
static Run run_enum(int m,U n,const PhaseMasks& pm){Run r;switch(m){
 case 0:r.primes=reference_simple(n);break;
 case 1:r.primes=compressed(n,32768,3,false);break;
 case 2:r.primes=compressed(n,32768,7,false,nullptr,true);break;
 case 3:r.primes=fast(n,pm,1,true).primes;break;
 case 4:r.primes=fast(n,pm,1,true,false,false,false,true).primes;break;
 case 5:r.packets.reserve(n/30+1);r.primes=compressed(n,32768,7,false,&r.packets,true);break;
 case 6:{auto z=fast(n,pm,2,true);r.primes=std::move(z.primes);r.packets=std::move(z.boundary);break;}
 }return r;}

// Bars of Figure 23: phase recomputation or transport, sequential or fused mask initialization.
static U run_ablation(int v,U n,const PhaseMasks& pm){return fast(n,pm,0,false,false,v<2,v%2==0).count;}

int main(int argc,char** argv){
 std::string mode=argc>1?argv[1]:"selftest";
 const PhaseMasks pm(32768,7);
 if(mode=="selftest"){
  unsigned lists=0,counts=0;
  for(U n=2;n<1500;n++){auto ref=baseline::byte_sieve(n);auto pk=reference_packets(ref,n);
   for(int m=0;m<7;m++){auto r=run_enum(m,n,pm);if(r.primes!=ref)throw std::runtime_error(std::string("list mismatch: ")+enum_names[m]+" n="+std::to_string(n));if(m>=5&&r.packets!=pk)throw std::runtime_error(std::string("packet mismatch: ")+enum_names[m]+" n="+std::to_string(n));++lists;}
   for(int v=0;v<4;v++){if(run_ablation(v,n,pm)!=ref.size())throw std::runtime_error(std::string("count mismatch: ")+ablation_names[v]+" n="+std::to_string(n));++counts;}}
  std::cout<<lists<<" list cases and "<<counts<<" count cases passed\n";return 0;}
 if(argc<4)return 2;
 U n=std::stoull(argv[2]);int reps=std::stoi(argv[3]);
 if(n<2||n>1000000000||reps<1||(mode!="enum"&&mode!="ablation"))return 2;
 pin_cpu0();
 auto ref=baseline::byte_sieve(n);
 std::cout<<"N,method,rep,primes,ms\n"<<std::setprecision(9);
 if(mode=="enum"){
  std::vector<int> methods;for(int m=0;m<7;m++)if(m||n<=4194303)methods.push_back(m);
  auto pk=reference_packets(ref,n);const int M=methods.size();
  for(int k=0;k<reps;k++)for(int j=0;j<M;j++){int m=methods[(j+k)%M];
   auto t=Clock::now();auto r=run_enum(m,n,pm);auto e=Clock::now();
   if(r.primes!=ref)throw std::runtime_error(std::string("list mismatch: ")+enum_names[m]);
   if(m>=5&&r.packets!=pk)throw std::runtime_error(std::string("packet mismatch: ")+enum_names[m]);
   std::cout<<n<<','<<enum_names[m]<<','<<k<<','<<r.primes.size()<<','<<std::chrono::duration<double,std::milli>(e-t).count()<<'\n'<<std::flush;}
 }else{
  for(int k=0;k<reps;k++)for(int j=0;j<4;j++){int v=(j+k)%4;
   auto t=Clock::now();U c=run_ablation(v,n,pm);auto e=Clock::now();
   if(c!=ref.size())throw std::runtime_error(std::string("count mismatch: ")+ablation_names[v]);
   std::cout<<n<<','<<ablation_names[v]<<','<<k<<','<<c<<','<<std::chrono::duration<double,std::milli>(e-t).count()<<'\n'<<std::flush;}
 }
 return 0;
}
