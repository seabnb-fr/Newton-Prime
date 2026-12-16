using U=uint64_t; using V=std::vector<U>;
using Clock=std::chrono::steady_clock;
static constexpr U MASKS[]={0x5555555555555555ULL,0x3333333333333333ULL,0x0f0f0f0f0f0f0f0fULL,0x00ff00ff00ff00ffULL,0x0000ffff0000ffffULL,0x00000000ffffffffULL};
// q(i) = indicator(2i+1). P(2i) = [i=1].
// Compressed Newton boundary b=T(q), c(2k)=k&1, c(2k+1)=b(k) XOR (k&1).
void lucas(V& a){
    // a.size() is a power of two, padding permits full involution.
    for(auto& x:a) { for(unsigned j=0;j<6;++j) x ^= (x & MASKS[j]) << (1u<<j); }
    const size_t block=std::min<size_t>(a.size(),1024);
    for(size_t base=0;base<a.size();base+=block) for(size_t h=1;h<block;h*=2) for(size_t i=base;i<base+block;i+=2*h)
        for(size_t j=0;j<h;++j) a[i+h+j]^=a[i+j];
    for(size_t h=block;h<a.size();h*=2) for(size_t i=0;i<a.size();i+=2*h)
        for(size_t j=0;j<h;++j) a[i+h+j]^=a[i+j];
}
std::vector<unsigned> small_primes(U n){
    std::vector<uint8_t> v(n+1,1); v[0]=0;if(n>0)v[1]=0;
    for(U p=2;p*p<=n;++p)if(v[p])for(U j=p*p;j<=n;j+=p)v[j]=0;
    std::vector<unsigned> r;for(U p=3;p<=n;p+=2)if(v[p])r.push_back(p);return r;
}
U oddlen(U n){return (n+1)/2;}
V alloc(U n){return V(std::bit_ceil(std::max<U>(1,(oddlen(n)+63)/64)),0);}
// Conventional byte sieve, outputs sorted primes, single thread.
std::vector<uint32_t> byte_sieve(U n){
    U m=oddlen(n);std::vector<uint8_t>a(m,1);if(m)a[0]=0;
    for(U p=3;p*p<=n;p+=2)if(a[p/2])for(U j=p*p/2;j<m;j+=p)a[j]=0;
    std::vector<uint32_t> out;if(n>=2)out.push_back(2);for(U j=1;j<m;++j)if(a[j])out.push_back(2*j+1);return out;
}
// Segmented odd bit sieve, optionally with periodic word-wheel pre-sieving.
V packed_sieve(U n,bool wheel){
    U m=oddlen(n); V a=alloc(n); auto ps=small_primes(std::sqrt(n));
    constexpr U W=3*5*7*11*13; constexpr U S=4096; // 32 KiB cache segments
    static const V pattern=[](){V v(W,~U(0));for(U w=0;w<W;++w)for(U b=0;b<64;++b){U k=2*(64*w+b)+1;if(k%3==0||k%5==0||k%7==0||k%11==0||k%13==0)v[w]&=~(U(1)<<b);}return v;}();
    static const auto extra=[](){std::vector<std::pair<U,V>> r;for(U p:{17,19,23,29,31,37,41,43,47,53,59,61}){V v(p,~U(0));for(U w=0;w<p;++w)for(U b=0;b<64;++b)if((2*(64*w+b)+1)%p==0)v[w]&=~(U(1)<<b);r.emplace_back(p,std::move(v));}return r;}();
    U words=(m+63)/64;
    for(U low=0;low<words;low+=S){U hi=std::min(words,low+S);U l=low*64,h=std::min(m,hi*64);
        if(wheel){U phase=low%W;for(U w=low;w<hi;++w){a[w]=pattern[phase];if(++phase==W)phase=0;}}
        else std::fill(a.begin()+low,a.begin()+hi,~U(0));
        if(wheel)for(auto& [p,pat]:extra){U phase=low%p,w=low;while(w<hi){U len=std::min(hi-w,p-phase);for(U j=0;j<len;++j)a[w+j]&=pat[phase+j];w+=len;phase=0;}}
        for(U p:ps){if(wheel&&p<=61)continue; U start=p*p/2;if(start>=h)break;if(start<l)start+=((l-start+p-1)/p)*p;
            for(U j=start;j<h;j+=p)a[j/64]&=~(U(1)<<(j%64));}
    }
    if(words&&m%64)a[words-1]&=(U(1)<<(m%64))-1;
    if(m)a[0]&=~U(1);
    if(wheel)for(U p:{3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61})if(p<=n)a[p/128]|=U(1)<<((p/2)%64);
    return a;
}
std::vector<uint32_t> enumerate(const V&a,U n){std::vector<uint32_t> out;if(n>=2)out.push_back(2);U m=oddlen(n);for(U i=0;i<(m+63)/64;++i){U x=a[i];while(x){U j=64*i+std::countr_zero(x);if(j<m)out.push_back(2*j+1);x&=x-1;}}return out;}
