"""Standalone certificate for Proposition S8.2 of the supplement. Python 3 standard library only."""
from itertools import combinations
from math import isqrt, comb

blocks = [(2,60),(66,28),(11,80),(17,72),(5,64),(23,8),(39,16),
          (41,2),(73,4),(49,0),(67,0),(95,0),(97,0),(98,0)]
witness = [5,11,23,39,41,46,49,67,70,77,89,95,97,98]

def prime(n):
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))

def submasks(n):
    r=n
    while True:
        yield r
        if r==0: break
        r=(r-1)&n

def B(v,m):
    assert v&m==0
    return {v|s for s in submasks(m)}

S={n for n in range(101) if sum(prime(s) for s in submasks(n))%2}
assert len(S)==47
assert S=={n for n in range(101) if sum(comb(n,k) for k in range(n+1) if prime(k))%2}
U=set()
for v,m in blocks:
    C=B(v,m); assert C<=S and not (C&U); U |= C
assert U==S and len(blocks)==14
assert set(witness)<=S and len(witness)==14
print('x,y,missing_index_in_smallest_block')
for x,y in combinations(witness,2):
    C=B(x&y,x^y)
    missing=sorted(C-S); assert missing
    print(f'{x},{y},{missing[0]}')
assert all(sum(comb(n+m,v+m) for v,m in blocks)%2==prime(n) for n in range(101))
print('PASS: 47 coefficients, exact minimum disjoint partition 14, 91 pair witnesses, 101 reconstruction checks.')
