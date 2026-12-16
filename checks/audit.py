"""Finite regressions independent of the analytic complexity proof."""
import sys,os,math,itertools,random
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'engine'))
import bulk_newton as bn,finite_newton as f,completion
import modular_generation as mg
from verify_modular_theorems import rank
assert __debug__
for method in ('crt','factor'):
 p,S,_=mg.generate(9,method)
 assert p==mg.reference(512)
 assert mg.zeta_bits(S,512)==sum(1<<j for j in p)
print('dyadic CRT and factor paths up to 511 OK')
n=2**16
a=bytearray(n)
for p in mg.reference(n):a[p]=1
b=f.zeta(a.copy())
for z in [a,b,a[1::2],b[1::2]]:
 allrows=[]
 for e in range(7):
  h=1<<e; odd=len(z)<n
  rows=[sum(int(z[h*j+r])<<j for j in range(512)) for r in range(h)]
  allrows+=rows
  assert rank(rows)==(h if odd else h//2+1)
  assert rank(allrows)==(2*h-1 if odd else [1,3][e] if e<2 else h+2)
  if e>=2 and not odd:assert len(set(rows))==h//2+2 and len(set(allrows))==h+3
print('depth and cumulative ranks, cardinalities through depth 6, 512 columns OK')
for w in range(1,7):
 for d in range(1,5):
  ds={t+2*j for t in range(1,2**w,2) for j in range(1,d+1)}
  L=math.lcm(*(next(k for k in range(1,m) if pow(2,k,m)==1) for m in ds))
  E=max(w,2,(2**w+2*d).bit_length())
  es=[1+L*((E-1+L-1)//L+i) for i in range(d)]
  for t in range(1,2**w,2):
   for j in range(1,d+1):
    m=t+2*j
    assert all(pow(2,e,m)==2 for e in es) and es[0]>=m.bit_length()
print('high-bit replication: all 24 sets of congruence certificates OK')
ps=f.reference(257)[1:]
for x in list(range(15,100001))+[10**k+i for k in range(6,80) for i in (-1,0,1)]:
 P=1
 for q in ps:
  if P*q>x:break
  P*=q
 B=P if x<=2*P else P*q//next(p for p in ps if p*x>=P*q)
 assert B<=x<=3*B and P*q%B==0
print('near-primorial tests OK')
rng=random.Random(301)
for B in [15,35,105]:
 for R in [1,2,3,4]:
  weights,plans=completion.systems(B,R)
  for phase,(free,inv,width) in enumerate(plans):
   J=[r for r in range(B) if math.gcd(r,B)==1 and (phase+r)%2]
   assert len(free)+width==len(J)
   for X in [[r] for r in J]+[rng.sample(J,rng.randrange(len(J)+1)) for _ in range(100)]:
    syndrome=0
    for r in X:syndrome^=weights[phase][r]
    for r in set(X)&set(free):syndrome^=weights[phase][r]
    assert set(inv(syndrome))==set(X)-set(free)
for N in [1007,4096,5231,16383,65536]:
 for R in (1,3,4):
  assert bn.generate(N,105,R,'wheel-rows','probe')[0]==f.reference(N)
try:bn.generate(65536,105,3,'wheel-rows','rank')
except ValueError:pass
else:raise AssertionError('unsafe rank bypass')
print('coordinate completion and guarded rank bypass OK')
for N in [63,255,1023,4095,65535]:
 points=list(range(math.isqrt(N),N+1,max(1,N//80)))+[N]
 for T in (N.bit_length()+1,32,63):
  ans=[]
  for native in ('1','0'):
   os.environ['U7_PYTHON_WINDOWS']=native
   ans.append(bn.batch_log_count(N,points,f.reference(math.isqrt(N)),T))
  assert ans[0][0]==ans[1][0] and ans[0][1]['correction_records']==ans[1][1]['correction_records']
  from bisect import bisect_right
  p=f.reference(N)
  assert all(ans[1][0][x]==bisect_right(p,x) for x in points)
print('15 bucket comparisons with reference, signed update totals matched')
