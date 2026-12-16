"""Direct masked-block OR products and block-dual decoding (no dense zeta).
Only small previously found primes are inputs to cyclic single-prime factors.
"""
from modular_generation import cyclic_column, setbits, reference
from math import isqrt
from functools import lru_cache

@lru_cache(maxsize=16384)
def partition(x,w):
    if not x: return frozenset()
    if x==(1<<(1<<w))-1: return frozenset({(0,(1<<w)-1)})
    h=1<<(w-1); lo=partition(x&((1<<h)-1),w-1); hi=partition(x>>h,w-1)
    common=lo&hi
    return frozenset((lo-hi)|{(v|h,m) for v,m in hi-lo}|{(v,m|h) for v,m in common})

def product(A,B):
    C=set()
    for v,m in A:
        for u,n in B:
            if v&n or u&m: continue
            k=(v|u,m|n)
            if k in C: C.remove(k)
            else: C.add(k)
    return C

def expand(A):
    out=0
    for v,m in A:
        r=m
        while True:
            out ^= 1<<(v|r)
            if not r: break
            r=(r-1)&m
    return out

def dual(A,w):
    mask=(1<<w)-1
    return {(v,mask^(v|m)) for v,m in A}

def generate(max_m):
    P=[2,3]; rows=[]
    for m in range(2,max_m):
        H=1<<m; w=m-1; n=H//2; C={(0,0)}; max_terms=1; total_pairs=0
        for p in P:
            if p==2: continue
            if p>isqrt(2*H-1): break
            rho=(-(H+1)*pow(2,-1,p))%p
            K=partition(1^cyclic_column(p,rho,n),w)
            total_pairs+=len(C)*len(K)
            C=product(C,K); max_terms=max(max_terms,len(C))
        decoded=expand(dual(C,w)); new=[H+1+2*r for r in setbits(decoded)]
        P.extend(new)
        rows.append((m,len(C),max_terms,expand(C).bit_count(),len(new),total_pairs))
    return P,rows

if __name__=='__main__':
    P,rows=generate(12); assert P==reference(1<<12)
    print('Direct masked-block generation (no dense zeta), seed [2,3], primes <4096:',len(P))
    print('m,final_xor_blocks,peak_xor_blocks,correction_ones,new_primes,block_pairs')
    for row in rows: print(','.join(map(str,row)))
