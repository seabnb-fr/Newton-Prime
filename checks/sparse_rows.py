"""Exhaustive selection of actual Newton rows; no assumptions on primes."""
from itertools import combinations
J=(0,3,5,6,8,9,11,14)
K=(15,7,11,13,14,3,5,9)
rows=[sum((j&k==j)<<i for i,j in enumerate(J)) for k in range(16)]
syndrome=[sum(((v&r).bit_count()%2)<<k for k,r in enumerate(rows)) for v in range(256)]
# A mask is a selection of rows; equal masked syndromes are collisions.
for s in range(1,5):
 for exact in (False,True):
  vs=[v for v in range(256) if v.bit_count()<=s]
  for n in range(9):
   ok=[]
   for ks in combinations(range(16),n):
    m=sum(1<<k for k in ks)
    t={(v.bit_count(),syndrome[v]&m) if exact else syndrome[v]&m for v in vs}
    if len(t)==len(vs):ok.append(ks)
   if ok:
    print(f's={s} exact_weight={exact} rows={n} solutions={len(ok)} example={ok[0]}');break
# An unrestricted six-bit linear sketch for <=2, specified as its kernel.
# Span{0b00011111,0b11100011}: nonzero weights 5,5,6.
u,v=31,227
assert sorted(x.bit_count() for x in (u,v,u^v))==[5,5,6]
basis=[]
for r in range(1,256):
 if (r&u).bit_count()%2 or (r&v).bit_count()%2:continue
 if r not in {0}:
  span={0}
  for x in basis:span|={y^x for y in list(span)}
  if r not in span:basis.append(r)
 if len(basis)==6:break
assert len(basis)==6
sketch=lambda x:sum(((x&r).bit_count()%2)<<i for i,r in enumerate(basis))
assert len({sketch(x) for x in range(256) if x.bit_count()<=2})==37
print('Unrestricted 6-bit linear sketch row masks:',basis)
# Express each row as a combination of the implemented Newton rows.
from functools import reduce
from operator import xor
comb={reduce(xor,(rows[K[i]] for i in range(8) if mask>>i&1),0):mask for mask in range(256)}
print('Combinations in original K order:',[comb[r] for r in basis])
