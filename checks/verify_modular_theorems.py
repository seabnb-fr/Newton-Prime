"""Finite certificates for the modular extension; Python standard library only."""
from modular_generation import period_and_bm, wheel_c, zeta_bits, setbits
from block_generation import expand, dual, product
from functools import lru_cache
from itertools import product as cartesian
from math import gcd

def poly_div(f,g):
    q=0
    while f.bit_length()>=g.bit_length():
        s=f.bit_length()-g.bit_length(); f^=g<<s; q^=1<<s
    assert f==0
    return q

@lru_cache(None)
def cyclo(M):
    f=(1<<M)|1
    for d in range(1,M):
        if M%d==0: f=poly_div(f,cyclo(d))
    return f

def translate(f):
    out=0; term=1
    while f:
        if f&1: out^=term
        f>>=1; term^=term<<1
    return out

def rank(rows):
    pivots={}
    for r in rows:
        while r:
            h=r.bit_length()-1
            if h not in pivots: pivots[h]=r; break
            r^=pivots[h]
    return len(pivots)

if __name__=='__main__':
    ntests=0
    for M in (3,5,7,15,21,35,105):
        L,T,P=period_and_bm(M); assert P==translate(cyclo(M))
        for H in (16,32):
            c=wheel_c(H,M,1<<((256*L-1).bit_length()))
            for e in range(9):
                k=1<<e
                rows=[sum(((c>>(k*n+r))&1)<<n for n in range(L)) for r in range(k)]
                assert rank(rows)==min(k,L),(M,H,e)
                ntests+=1
    print('7 independently constructed shifted cyclotomic polynomials match BM')
    print(ntests,'finite decimation-rank tests match exact wheel formula')
    w=3; N=1<<w
    cubes=[]
    for digits in cartesian((0,1,2),repeat=w):
        cubes.append((sum((d==1)<<i for i,d in enumerate(digits)),sum((d==2)<<i for i,d in enumerate(digits))))
    for a in cubes:
        assert expand(dual({a},w))==zeta_bits(expand({a}),N)
        for b in cubes:
            x=expand({a}); y=expand({b}); expected=zeta_bits(zeta_bits(x,N)&zeta_bits(y,N),N)
            assert expand(product({a},{b}))==expected
    print('27 block duals and 729 block products checked exhaustively in 3 bits')
