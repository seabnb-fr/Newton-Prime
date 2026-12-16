#!/usr/bin/env python3
"""Finite direct-syndrome prototype for U7 v1.8.

Uses Harvey's quadratic-form identity, selected individual Newton rows or
Frobenius-compressed moments, exact Legendre or Meissel--Lehmer counts and certified
forward square corrections. The quadratic pair loops and Legendre oracle
are finite controls, NOT the asymptotically optimal bulk arithmetic engine.
Only the initial prefix is sieved before decoding. The full reference
sieve is invoked after generation to check the output.
"""
from bisect import bisect_right
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import isqrt, comb, gcd
from time import perf_counter
import argparse, csv, random


def reference(N):
    if N < 2: return []
    a=bytearray(b'\x01')*(N+1); a[:2]=b'\0\0'
    for p in range(2,isqrt(N)+1):
        if a[p]: a[p*p:N+1:p]=b'\0'*((N-p*p)//p+1)
    return [i for i,v in enumerate(a) if v]


def gf_mul(a,b,m,poly):
    out=0; high=1<<m
    while b:
        if b&1: out^=a
        b>>=1; a<<=1
        if a&high: a^=poly
    return out


def gf_pow(a,e,m,poly):
    out=1
    while e:
        if e&1: out=gf_mul(out,a,m,poly)
        a=gf_mul(a,a,m,poly); e>>=1
    return out


def poly_mod(a,b):
    while a and a.bit_length()>=b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a


def irreducible(m):
    # Small-degree portable construction for the finite experiment only.
    for f in range((1<<m)|1,1<<(m+1),2):
        if all(poly_mod(f,g) for d in range(1,m//2+1)
               for g in range(1<<d,1<<(d+1))):
            return f
    raise ValueError('no irreducible polynomial')


def zeta(a):
    a=list(a); h=1
    while h<len(a):
        for b in range(0,len(a),2*h):
            for i in range(h): a[b+h+i]^=a[b+i]
        h*=2
    return a


def row_system(B,R):
    assert B>=2 and 1<=R<=B
    m=(B-1).bit_length(); mask=(1<<m)-1
    D=min(m,R.bit_length())
    T=[u for u in range(mask+1) if u.bit_count()<=D]
    weights=[sum(1<<i for i,u in enumerate(T) if not j&u) for j in range(B)]
    return m, D, T, weights


def odd_system(B,R):
    m,D,T,raw=row_system(B,R); mask=(1<<m)-1
    k=m+(B==1<<m); poly=irreducible(k); extra=(1<<m) if k>m else 0
    W=[0]*B; channels=[]
    for i,e in enumerate(range(1,2*R,2)):
        # alpha(j) is affine in complemented digits of j, and nonzero on the block.
        values=[gf_pow(extra|u,e,k,poly) for u in range(mask+1)]
        coeff=zeta(values)
        assert all(v==0 or u.bit_count()<=e.bit_count() for u,v in enumerate(coeff))
        assert all(v==0 or u in T for u,v in enumerate(coeff))
        for j in range(B):
            alpha=extra|(mask^j); assert alpha
            a=values[mask^j]
            # Independently verify the factorisation through individual Newton rows.
            b=0
            for u in T:
                if not u&j: b^=coeff[u]
            assert a==b
            W[j]|=a<<(k*i)
        channels.append(coeff)
    return k*R,W,(m,D,k,poly,channels)


def make_table(weights,R,positions=None):
    positions=list(range(len(weights))) if positions is None else list(positions)
    table={0:()}; B=len(positions)
    for k in range(1,min(B,R)+1):
        for p in combinations(positions,k):
            s=0
            for i in p:s^=weights[i]
            assert s not in table, ('collision',p,table.get(s))
            table[s]=p
    assert len(table)==sum(comb(B,k) for k in range(min(B,R)+1))
    return table


def select_context_rows(weights,S,J):
    """Independent original measurement rows restricted to the known lanes."""
    basis={}; chosen=[]
    for i in range(S):
        x=sum(1<<j for j,r in enumerate(J) if (weights[r]>>i)&1)
        while x:
            h=x.bit_length()-1
            if h in basis:x^=basis[h]
            else:
                basis[h]=x; chosen.append(i); break
    return chosen


def full_inverse(weights,J):
    """Invert a full-rank binary basis by small byte tables, not a 2^rank table."""
    basis={}; d=len(J)
    for i,r in enumerate(J):
        x=weights[r]; y=1<<i
        while x:
            h=x.bit_length()-1
            if h in basis:
                a,b=basis[h]; x^=a; y^=b
            else:
                basis[h]=(x,y); break
        assert x
    def linear_inv(x):
        y=0
        while x:
            a,b=basis[x.bit_length()-1]; x^=a; y^=b
        return y
    tables=[]
    for k in range(0,d,8):
        tables.append([linear_inv(b<<k) for b in range(1<<min(8,d-k))])
    def decode(x):
        y=0
        for table in tables:
            y^=table[x&255];x>>=8
        out=[]
        while y:
            i=(y&-y).bit_length()-1;y&=y-1;out.append(J[i])
        return out
    return decode


def context_system(B,R,kind):
    assert B%2==1
    if kind=='wheel-rows':
        _,_,T,raw=row_system(B,R); S=len(T)
    elif kind=='wheel-odd':
        S,raw,_=odd_system(B,R)
    else: raise ValueError(kind)
    all_weights=[]; decoders=[]; widths=[]; sizes=[]; full=[]
    for q in (0,1):
        J=[r for r in range(B) if gcd(r,B)==1 and (q+r)%2==1]
        chosen=select_context_rows(raw,S,J)
        weights=[0]*B
        for r in J:weights[r]=sum(((raw[r]>>i)&1)<<k for k,i in enumerate(chosen))
        d=len(chosen); widths.append(d); all_weights.append(weights)
        if d==len(J):
            decode=full_inverse(weights,J); size=sum(1<<min(8,d-k) for k in range(0,d,8)); full.append(True)
        else:
            table=make_table(weights,R,J); size=len(table); decode=lambda x,t=table:t.get(x,()); full.append(False)
        decoders.append(decode);sizes.append(size)
    return all_weights,decoders,widths,sizes,full


def verify_contexts():
    rng=random.Random(7412); stats=Counter()
    for B in (15,105):
        for R in (1,2,3,4,5):
            for kind in ('wheel-rows','wheel-odd'):
                weights,dec,widths,sizes,full=context_system(B,R,kind)
                for q in (0,1):
                    J=[r for r in range(B) if gcd(r,B)==1 and (q+r)%2==1]
                    masks=range(1<<len(J)) if len(J)<=4 else (rng.getrandbits(len(J)) for _ in range(3000))
                    for mask in masks:
                        p=[j for i,j in enumerate(J) if (mask>>i)&1]; s=0
                        for r in p:s^=weights[q][r]
                        z=list(dec[q](s))
                        assert len(z)<=len(p)
                        if full[q] or len(p)<=R:assert z==p
                        else:assert len(z)<len(p)
                        stats['context state tests']+=1
    return stats

def verify_codes():
    stats=Counter(); rng=random.Random(7412)
    for B in (7,8,15,16,30,31,32,63,105):
        for R in (1,2,3):
            m,D,T,W=row_system(B,R); S=len(T)
            So,Wo,meta=odd_system(B,R)
            for kind,weights in [('rows',W),('odd',Wo)]:
                table=make_table(weights,R); stats['sparse supports']+=len(table)
                if B<=16:
                    # Exhaustive verification of the one-sided certificate, including collisions.
                    states=range(1<<B)
                else:
                    states=(rng.getrandbits(B) for _ in range(1000))
                for x in states:
                    s=0; p=[]; y=x
                    while y:
                        j=(y&-y).bit_length()-1; y&=y-1; s^=weights[j]; p.append(j)
                    q=table.get(s,())
                    assert len(q)<=len(p)
                    assert (len(q)==len(p)) == (len(p)<=R)
                    if len(q)==len(p): assert tuple(p)==q
                    stats['certificate states']+=1
            # Test factorisation from actual zero-padded local Newton vectors.
            m,D,k,poly,channels=meta
            for _ in range(100):
                x=[rng.randrange(2) for _ in range(B)]; c=zeta(x+[0]*((1<<m)-B))
                expected=0
                for j,v in enumerate(x):
                    if v: expected^=Wo[j]
                actual=0
                for i,coeff in enumerate(channels):
                    u=0
                    for t in T:
                        if c[((1<<m)-1)^t]: u^=coeff[t]
                    actual|=u<<(i*k)
                assert actual==expected
                stats['Newton to odd-moment tests']+=1
    return stats


class LegendreCount:
    """Independent exact count oracle, using only small primes.

    This is deliberately not the asymptotic simultaneous count algorithm.
    The wheel is a constant-size accelerator for the Legendre recursion.
    """
    def __init__(self,small):
        self.p=tuple(small); self.a=len(small)
        self.wheels=[(1,[0,1])]
        for p in small[:5]:
            M=self.wheels[-1][0]*p; ps=small[:len(self.wheels)]
            prefix=[0]
            for i in range(1,M+1):prefix.append(prefix[-1]+all(i%q for q in ps))
            self.wheels.append((M,prefix))
        @lru_cache(maxsize=500000)
        def phi(x,a):
            if x<=0:return 0
            if a==0:return x
            if a<len(self.wheels):
                M,pre=self.wheels[a]; q,r=divmod(x,M)
                return q*pre[M]+pre[r]
            p=self.p[a-1]
            if x<=p:return 1
            # If x lies inside the complete seed range and remaining composites
            # cannot occur, count the surviving seed primes directly.
            if x<=self.p[-1] and p*p>=x:
                return 1+bisect_right(self.p,x)-a
            return phi(x,a-1)-phi(x//p,a-1)
        self.phi=phi
    def pi(self,x):
        if x<2:return 0
        if self.p and x<=self.p[-1]:return bisect_right(self.p,x)
        return self.phi(x,self.a)+self.a-1


def icbrt(x):
    # Floating estimate is corrected by exact integer comparisons.
    a=int(x**(1/3))
    while (a+1)**3<=x:a+=1
    while a**3>x:a-=1
    return a


class LehmerCount(LegendreCount):
    """Exact Meissel--Lehmer count from the sqrt(N) seed.
    This finite implementation is not Chen's asymptotic batch count oracle.
    """
    def __init__(self,small,limit):
        super().__init__(small)
        p=self.p; phi=self.phi
        @lru_cache(maxsize=500000)
        def pi(x):
            if x<=limit:return bisect_right(p,x)
            a=bisect_right(p,isqrt(isqrt(x)))
            b=bisect_right(p,isqrt(x))
            c=bisect_right(p,icbrt(x))
            total=phi(x,a)+a-1
            # Remove products of two and three primes > p_a.
            for i in range(a,b):
                w=x//p[i];total-=pi(w)-i
                if i<c:
                    lim=bisect_right(p,isqrt(w))
                    for j in range(i,lim):total-=pi(w//p[j])-j
            return total
        self.pi=pi


def verify_lehmer():
    N=1000000; p=reference(N); oracle=LehmerCount(reference(isqrt(N)),isqrt(N))
    points=list(range(10000))+[random.Random(7412+i).randrange(N+1) for i in range(1000)]+[N-1,N]
    for x in points: assert oracle.pi(x)==bisect_right(p,x),(x,oracle.pi(x),bisect_right(p,x))
    return len(points)

def generate(N,B=105,R=3,kind='rows',large_factor=32,oracle='legendre'):
    if N<2:return [],Counter(),{}
    t0=perf_counter(); stats=Counter()
    root=isqrt(N); small=reference(root)
    if N<32: return reference(N),stats,{'seed_only':True,'elapsed_ms':(perf_counter()-t0)*1000}
    # Full large blocks: ensure no forward correction can affect its own block.
    W=B*max(1,min(large_factor,(8*(root+1))//B))
    if W>8*(root+1):
        return reference(N),stats,{'seed_only':True,'elapsed_ms':(perf_counter()-t0)*1000}
    prefix_end=min(N,((max(root, B if kind.startswith('wheel-') else 0)//W)+1)*W-1)
    primes=reference(prefix_end)
    if kind=='rows':
        m,D,T,weights=row_system(B,R); S=len(T)
    elif kind=='odd':
        S,weights,_=odd_system(B,R)
    elif kind.startswith('wheel-'):
        weights_by,decoders,widths,sizes,full=context_system(B,R,kind)
        S=max(widths)
    else: raise ValueError(kind)
    if not kind.startswith('wheel-'):
        table=make_table(weights,R)
        weights_by=[weights,weights]; decoders=[lambda x:table.get(x,())]*2
        widths=[S,S];sizes=[len(table)]*2;full=[False,False]
    t1=perf_counter()
    sigma=[0]*(N//B+1)
    def toggle(u):
        q,r=divmod(u,B); sigma[q]^=weights_by[q&1][r]
    # Compute each compressed channel directly from the quadratic forms.
    # No target indicator is materialised here.
    for a in range(1,root+1,2):
        a2=a*a
        for k in (4,2):
            nrep=isqrt((N-a2)//k); stats['quadratic pairs']+=nrep
            for b in range(1,nrep+1):toggle(a2+k*b*b)
    for a in range(3,isqrt(2*N)+1,2):
        a2=a*a
        low=max(1,isqrt(max(0,(a2-N-1)//2))+1) if a2>N else 1
        high=a//2
        for b in range(low,high+1):
            u=a2-2*b*b
            if u<=N: toggle(u); stats['quadratic pairs']+=1
    t2=perf_counter()
    # For seed primes remove all nonprime (a,e) terms from Harvey's formula.
    def square_multiples(p):
        for a in range(3,isqrt(N//p)+1,2):
            toggle(a*a*p); stats['square corrections']+=1
    for p in small:
        if p==2:continue
        square_multiples(p)
        pe=p*p
        while pe<=N:
            for a in range(1,isqrt(N//pe)+1,2):
                toggle(a*a*pe); stats['power corrections']+=1
            pe*=p
    for p in primes:
        if p>root: square_multiples(p)
    t3=perf_counter()
    count=LehmerCount(small,root) if oracle=='lehmer' else LegendreCount(small); last_pi=len(primes)
    for lo in range(prefix_end+1,N+1,W):
        hi=min(N,lo+W-1); assert lo%B==0
        found=[]
        for q in range(lo//B,hi//B+1):
            s=sigma[q]; stats['small blocks']+=1
            if s:stats['nonzero syndromes']+=1
            for r in decoders[q&1](s):
                u=q*B+r
                # The last block was zero padded. Never allow a false out-of-range
                # hit to enter output. A truncated false hit only increases undercount.
                if u<=hi: found.append(u)
        true_pi=count.pi(hi); stats['count queries']+=1
        actual=true_pi-last_pi
        assert len(found)<=actual, (N,kind,lo,hi,found,actual)
        if len(found)!=actual:
            stats['fallback large blocks']+=1; stats['fallback integers']+=hi-lo+1
            found=[u for u in range(lo|1,hi+1,2)
                   if all(u%p for p in small if p*p<=u)]
            assert len(found)==actual
        else:stats['certified large blocks']+=1
        # All entries are now certified, not merely plausible sparse solutions.
        primes.extend(found); last_pi=true_pi
        for p in found: square_multiples(p)
    t4=perf_counter()
    return primes,stats,dict(B=B,R=R,kind=kind,oracle=oracle,S=S,width_even=widths[0],width_odd=widths[1],
              large_width=W,table_size=sum(sizes) if kind.startswith('wheel-') else sizes[0],
              nominal_syndrome_bits=((len(sigma)+1)//2)*widths[0]+(len(sigma)//2)*widths[1],initial_prefix=prefix_end,
              full_rank_contexts=sum(full),
              setup_ms=1000*(t1-t0),quadratic_ms=1000*(t2-t1),seed_correction_ms=1000*(t3-t2),
              certify_decode_ms=1000*(t4-t3),elapsed_ms=1000*(t4-t0),
              count_cache_entries=count.phi.cache_info().currsize)


def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--verify',action='store_true'); ap.add_argument('--max-power',type=int,default=20); ap.add_argument('--csv')
    ap.add_argument('--limit',type=int); ap.add_argument('--block',type=int,default=105); ap.add_argument('--capacity',type=int,default=4)
    ap.add_argument('--mode',choices=('rows','odd','wheel-rows','wheel-odd'),default='wheel-rows')
    ap.add_argument('--oracle',choices=('legendre','lehmer'),default='lehmer'); ap.add_argument('--output'); ap.add_argument('--check',action='store_true')
    args=ap.parse_args()
    if args.limit is not None:
        p,stats,metrics=generate(args.limit,args.block,args.capacity,args.mode,512,args.oracle)
        if args.check: assert p==reference(args.limit)
        print('primes',len(p),flush=True); print(dict(metrics),flush=True); print(dict(stats),flush=True)
        if args.output:
            with open(args.output,'w') as f: f.writelines(f'{x}\n' for x in p)
        return
    if args.verify:
        print('CODE VERIFICATION',dict(verify_codes()),flush=True)
        print('CONTEXT VERIFICATION',dict(verify_contexts()),flush=True)
        print('COUNT VERIFICATION',verify_lehmer(),flush=True)
        # Include non-aligned ends, tiny bounds, heavy blocks and sparse blocks.
        tests=0
        for N in list(range(32,160))+[211,997,1000,1023,1024,1025,4095,4096,4097,7919]:
            ref=reference(N)
            for B,R in ((7,1),(15,2),(15,3),(105,2)):
                for kind in ('rows','odd'):
                    p,_,_=generate(N,B,R,kind,4); assert p==ref,(N,B,R,kind); tests+=1
        print('EXACT PRIME CONFIGURATIONS',tests,flush=True)
    rows=[]
    for k in range(16,args.max_power+1,2):
        N=(1<<k)-1
        for B,R in ((15,3),(105,3)):
            for kind in ('rows','odd'):
                p,stats,metrics=generate(N,B,R,kind); ref=reference(N)
                assert p==ref,(N,B,R,kind)
                row=dict(N=N,primes=len(p),**metrics,**stats);rows.append(row); print(row,flush=True)
    if args.csv and rows:
        keys=list(dict.fromkeys(x for r in rows for x in r))
        with open(args.csv,'w',newline='') as f:
            w=csv.DictWriter(f,keys);w.writeheader();w.writerows(rows)
if __name__=='__main__':main()
