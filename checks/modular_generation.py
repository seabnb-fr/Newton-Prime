"""Exact dyadic prime generation via cyclic Newton/CRT recurrences.
Only the seed primes 2,3 are supplied. No primality oracle is used in generate().
Python 3 standard library; optional NumPy for fast reference sieve.
"""
from math import isqrt, gcd
from time import perf_counter

def zeta_bits(x, n):
    """Boolean zeta transform of n=2^k bits, stored as a Python integer."""
    h=1
    while h<n:
        mask=((1<<n)-1)//((1<<h)+1)
        x ^= (x & mask)<<h
        h*=2
    return x

def setbits(x):
    while x:
        t=x&-x; yield t.bit_length()-1; x^=t

def cyclic_column(d, rho, n):
    """Output coefficient rho of (1+X)^t mod (X^d-1), 0<=t<n."""
    state=1; mask=(1<<d)-1; out=bytearray((n+7)//8)
    for t in range(n):
        if (state>>rho)&1: out[t//8] |= 1<<(t%8)
        state ^= ((state<<1)&mask)|(state>>(d-1))
    return int.from_bytes(out,'little')

def crt_divisors(primes,H):
    """Squarefree divisors that have at least one odd multiple in [H,2H)."""
    # Do NOT prune on interval intersection while generating products: a
    # product may only intersect when its parent does, but size alone suffices.
    D=[1]
    for p in primes:
        D += [d*p for d in D if d*p<2*H]
    return [d for d in D if (-(H+1)*pow(2,-1,d))%d < H//2]  # d=1 works in Python

def correction_crt(H,small):
    D=crt_divisors(small,H); n=H//2; c=0
    for d in D:
        rho=(-(H+1)*pow(2,-1,d))%d
        c ^= cyclic_column(d,rho,n)
    return c,len(D)

def correction_factor(H,small,phases=None):
    """Factored Newton product, evaluated via Z-conjugated OR convolution."""
    n=H//2; c=1
    for p in small:
        rho=phases[p] if phases is not None else (-(H+1)*pow(2,-1,p))%p
        k=1^cyclic_column(p,rho,n)
        c=zeta_bits(zeta_bits(c,n)&zeta_bits(k,n),n)
    return c

def expand_odd(c):
    return sum(1<<(2*t+1) for t in setbits(c))

def generate(max_m, method='crt'):
    """Return primes <2^max_m and their Newton support as a bitset."""
    P=[2,3]; S=1<<2; rows=[]; phases={}
    for m in range(2,max_m):
        H=1<<m; n=H//2
        small=[p for p in P if p>2 and p<=isqrt(2*H-1)]
        t0=perf_counter()
        if method=='crt': c,nd=correction_crt(H,small)
        else:
            phases={p: ((phases[p]-H//4)%p if p in phases else (-(H+1)*pow(2,-1,p))%p) for p in small}
            c=correction_factor(H,small,phases); nd=None
        # Decode the odd candidate primes directly from correction coefficients.
        new=[H+1+2*r for r in setbits(zeta_bits(c,n))]
        # Full dyadic Newton support is old block followed by old XOR correction.
        S |= (S^expand_odd(c))<<H
        P.extend(new)
        rows.append((m,len(small),nd,c.bit_count(),len(new),perf_counter()-t0))
    return P,S,rows

def reference(N):
    a=bytearray(b'\1')*N; a[:2]=b'\0\0'
    for p in range(2,isqrt(N-1)+1):
        if a[p]: a[p*p::p]=b'\0'*((N-1-p*p)//p+1)
    return [i for i in range(N) if a[i]]

def wheel_c(H,M,n):
    f=sum(1<<r for r in range(n) if gcd(H+1+2*r,M)==1)
    return zeta_bits(f,n)

def period_and_bm(M):
    """Independent exact cyclic orbit for small wheels; BM on output."""
    state=1; mask=(1<<M)-1; target=sum(1<<r for r in range(M) if gcd(2*r+1,M)==1)
    seen={}; seq=[]
    while state not in seen:
        seen[state]=len(seq); seq.append((state&target).bit_count()%2)
        state ^= ((state<<1)&mask)|(state>>(M-1))
    start=seen[state]; period=len(seq)-start
    tail=seq[start:]; exact=next(k for k in range(1,period+1) if period%k==0 and all(tail[i]==tail[i%k] for i in range(period)))
    assert all(seq[i]==tail[(i-start)%exact] for i in range(start))
    s=(tail*((2*M+len(tail)-1)//len(tail)))[:2*M]
    C=B=1; L=0; last=-1; history=0
    for i,bit in enumerate(s):
        history=(history<<1)|bit
        if (C&history).bit_count()%2:
            T=C; C^=B<<(i-last)
            if 2*L<=i: L=i+1-L; B=T; last=i
    phi=sum(gcd(r,M)==1 for r in range(M)); assert L==phi
    poly=sum(1<<(L-i) for i in range(L+1) if C>>i&1)
    return L,exact,poly

if __name__=='__main__':
    P,S,rows=generate(14); Q=reference(1<<14)
    assert P==Q
    assert list(setbits(zeta_bits(S,1<<14)))==Q
    P2,S2,_=generate(17,'factor'); assert P2==reference(1<<17)
    assert list(setbits(zeta_bits(S2,1<<17)))==P2
    print('CRT generation (seed 2,3 only): primes <16384, count',len(P))
    print('Factored generation with phase transfer: primes <131072, count',len(P2))
    print('m,small_primes,active_divisors,correction_ones,new_primes,seconds')
    for m,k,d,c,n,t in rows: print(f'{m},{k},{d},{c},{n},{t:.6f}')
    for H in (4,8,16,32,64,128,256):
        small=[p for p in Q if 2<p<=isqrt(2*H-1)]
        c,_=correction_crt(H,small); assert c==correction_factor(H,small)
        print('H',H,'C',list(setbits(expand_odd(c))),'new',[H+1+2*r for r in setbits(zeta_bits(c,H//2))])
    for H in (4,8,16,32,64,128):
        for M in (3,5,7,15,21,35,105):
            c=wheel_c(H,M,2*H); d=wheel_c(2*H,M,H)
            assert d==((c^(c>>(H//2)))&((1<<H)-1))
    print('42 dyadic phase transfers verified')
    for M in (3,5,7,15,21,35,105):
        L,T,P=period_and_bm(M); print('M,rank,period,polynomial_bits:',M,L,T,hex(P))
