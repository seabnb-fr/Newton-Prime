"""Exact CRT count of every presieve context; no enumeration of the wheel period."""
from fractions import Fraction
from math import prod
from itertools import combinations
R=(1,7,11,13,17,19,23,29)
P=(7,11,13,17,19,23,29,31,37,41)
L=prod(P)
F=[prod(p-len({R[i]%p for i in range(8) if m>>i&1}) for p in P) for m in range(256)]
D=F.copy()
for i in range(8):
 for m in range(256):
  if not(m>>i&1):D[m]-=D[m|1<<i]
assert sum(D)==L and min(D)>=0
# Independent CRT distribution via iterative intersections.
A=[0]*256; A[255]=1
for p in P:
 B=[0]*256
 for q in range(p):
  b=sum(((30*q+r)%p!=0)<<i for i,r in enumerate(R))
  for a,x in enumerate(A):B[a&b]+=x
 A=B
assert A==D
hist=[sum(x for m,x in enumerate(D) if m.bit_count()==k) for k in range(9)]
print('period_packets',L)
print('mean_width',float(Fraction(sum(k*n for k,n in enumerate(hist)),L)))
print('probabilities',[round(n/L,10) for n in hist])
print('exact_counts',hist)
print('reduction',1-sum(k*n for k,n in enumerate(hist))/(8*L))
for q in range(73,80):
 cand=[30*q+r for r in R if all((30*q+r)%p for p in P)]
 print(q,cand)
