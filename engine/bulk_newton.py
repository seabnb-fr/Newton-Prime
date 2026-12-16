#!/usr/bin/env python3
"""Finite standalone arithmetic engine; not the sharp sublinear circuit."""
import os
import argparse, ctypes as C, json, math, random, time
from bisect import bisect_left,bisect_right
from collections import Counter,defaultdict
from functools import lru_cache
from pathlib import Path
import numpy as np
import finite_newton as old
P=998244353
lib=C.CDLL(str(Path(__file__).with_name('bulk.so')))
u8=np.ctypeslib.ndpointer(np.uint8,flags='C_CONTIGUOUS');u32=np.ctypeslib.ndpointer(np.uint32,flags='C_CONTIGUOUS')
lib.parity_product.argtypes=[u8,C.c_size_t,u8,C.c_size_t,u8];lib.parity_product.restype=None
lib.carryless_product.argtypes=lib.parity_product.argtypes;lib.carryless_product.restype=None
lib.mod_product.argtypes=[u32,C.c_size_t,u32,C.c_size_t,u32,C.c_size_t];lib.mod_product.restype=C.c_int

def parity_product(a,b,engine="carryless"):
 a=np.ascontiguousarray(a,dtype=np.uint8);b=np.ascontiguousarray(b,dtype=np.uint8)
 z=np.zeros(len(a)+len(b)-1,np.uint8);(lib.carryless_product if engine=="carryless" else lib.parity_product)(a,len(a),b,len(b),z);return z

def mul(a,b,n):
 a=np.ascontiguousarray(a[:n],dtype=np.uint32);b=np.ascontiguousarray(b[:n],dtype=np.uint32)
 z=np.zeros(n,np.uint32)
 if len(a) and len(b):
  if lib.mod_product(a,len(a),b,len(b),z,n):raise ValueError('NTT length exceeds 2^23')
 return z.astype(np.int64)

def reciprocal(f,n):
 g=np.array([pow(int(f[0]),P-2,P)],np.int64)
 while len(g)<n:
  m=min(n,2*len(g));v=(-mul(f,g,m))%P;v[0]=(v[0]+2)%P;g=mul(g,v,m)
 return g

def exp_series(h,n,inv):
 g=np.ones(1,np.int64)
 while len(g)<n:
  m=min(n,2*len(g));d=(g[1:]*np.arange(1,len(g)))%P
  log=np.zeros(m,np.int64)
  if len(d):log[1:]=mul(d,reciprocal(g,m),m-1)*inv[1:m]%P
  v=(h[:m]-log)%P;v[0]=(v[0]+1)%P;g=mul(g,v,m)
 return g

def exact_bucket(u,T,precision=96):
 """Certified interval powering; fall back to exact big integers only if the
 two bit lengths disagree. All interval endpoints and exponents are integers."""
 def mul_interval(a,b):
  l=a[0]*b[0];h=a[1]*b[1];e=a[2]+b[2]
  shift=max(0,h.bit_length()-precision)
  if shift:l>>=shift;h=(h+(1<<shift)-1)>>shift;e+=shift
  return l,h,e
 acc=(1,1,0);base=(u,u,0);v=T
 while v:
  if v&1:acc=mul_interval(acc,base)
  v>>=1
  if v:base=mul_interval(base,base)
 l,h,e=acc
 if l.bit_length()==h.bit_length():return l.bit_length()+e-1
 return pow(u,T).bit_length()-1

def batch_log_count(N,points,small,T=128):
 """Exact bucket f(u)=floor(log2(u**T)); signed window correction."""
 assert 0<N<P and T>=N.bit_length()+1
 assert all(math.isqrt(N)<=x<=N for x in points)
 if not points:return {},{}
 @lru_cache(maxsize=500000)
 def f(u):return exact_bucket(int(u),T)
 points=sorted(set(points));threshold=[f(x) for x in points];M=threshold[-1]+1
 if M>=P:raise ValueError('bucket degree exceeds field characteristic')
 inv=np.zeros(M+1,np.int64);inv[1]=1
 for j in range(2,M+1):inv[j]=P-(P//j)*int(inv[P%j])%P
 def first_gt(j,lower=1):
  # Floating point provides a guess only. Exact monotone comparisons verify it.
  v=max(lower,min(2*N+1,math.ceil(2**((j+1)/T))))
  if (v==lower or f(v-1)<=j) and (v==2*N+1 or f(v)>j):return v
  lo,hi=lower,2*N+1
  while lo<hi:
   mid=(lo+hi)//2
   if f(mid)<=j:lo=mid+1
   else:hi=mid
  return lo
 A=np.zeros(M,np.int64);prev=1;transitions=[]
 max_bucket=f(2*N)
 for j in range(max_bucket+1):
  v=first_gt(j,prev);transitions.append(v)
  if j<M:A[j]=v-prev
  prev=v
 # f(u) is exactly the number of crossed bucket transitions.
 # This replaces expensive powering during window correction by C binary search.
 f=lambda u:bisect_right(transitions,u)
 H=np.zeros(M,np.int64)
 for p in small:
  fp=f(p); k=(M-1)//fp
  if k:H[fp:fp*(k+1):fp]=(H[fp:fp*(k+1):fp]-inv[1:k+1])%P
 D=exp_series(H,M,inv);C0=mul(A,D,M);C0=np.cumsum(C0,dtype=np.int64)%P
 w=N.bit_length();intervals=[]
 # First establish m<2N from T>=w+1, then bound distinct factors by
 # the largest initial prime product <=2N. Floor subadditivity loses at
 # most one bucket per multiplication. No floating bound enters the proof.
 J=0;prod=1
 for p in small:
  if prod*p>2*N:break
  prod*=p;J+=1
 for x,j in zip(points,threshold):
  end=transitions[min(j+J,len(transitions)-1)]-1
  if intervals and x+1<=intervals[-1][1]+1:intervals[-1][1]=max(intervals[-1][1],end)
  else:intervals.append([x+1,end])
 diff=[0]*(len(points)+1);records=0;products=0
 pruned=0
 if os.environ.get("U7_PYTHON_WINDOWS")=="1":
  for lo,hi in intervals:
   fs=[[] for _ in range(hi-lo+1)]
   for p in small:
    for m in range(((lo+p-1)//p)*p,hi+1,p):fs[m-lo].append(p)
   for m,fac in zip(range(lo,hi+1),fs):
    upper=bisect_left(points,m); ds=[(1,0,1)]
    for p in fac:ds += [(d*p,e+f(p),-sign) for d,e,sign in ds]
    products+=1
    for d,e,sign in ds:
     idx=bisect_left(threshold,e+f(m//d),0,upper)
     if idx<upper:diff[idx]+=sign;diff[upper]-=sign;records+=1
 else:
  ar=[np.ascontiguousarray(v,dtype=np.int32) for v in (transitions,small,points,threshold,intervals)]
  diff=np.zeros(len(points)+1,np.int64);stats=np.zeros(3,np.int64)
  i32=np.ctypeslib.ndpointer(np.int32,flags='C_CONTIGUOUS')
  i64=np.ctypeslib.ndpointer(np.int64,flags='C_CONTIGUOUS')
  lib.windows.argtypes=[i32,C.c_int,i32,C.c_int,i32,i32,C.c_int,i32,C.c_int,i64,i64]
  if lib.windows(ar[0],len(ar[0]),ar[1],len(ar[1]),ar[2],ar[3],len(points),ar[4],len(intervals),diff,stats):raise MemoryError()
  diff=diff.tolist();products,records,pruned=map(int,stats)
 out={};carry=0
 for i,x in enumerate(points):
  carry+=diff[i];phi=(int(C0[threshold[i]])-carry)%P
  assert 0<=phi<=x
  out[x]=phi+len(small)-1
 return out,dict(pruned=pruned,bucket_degree=M,correction_integers=products,correction_records=records,boundaries=len(points),T=T,max_distinct_factors=J)

def slices(a,B):
 groups=defaultdict(list)
 for x in a:
  q,r=divmod(x,B);groups[r].append(q)
 out={}
 for r,qs in groups.items():
  low=min(qs);v=np.zeros(max(qs)-low+1,np.uint8)
  for q in qs:v[q-low]^=1
  out[r]=(low,v)
 return out

def bulk_syndromes(N,B,weights,threshold=2048,engine="carryless"):
 sigma=np.zeros(N//B+1,np.uint64);weights=np.asarray(weights,np.uint64);st=Counter()
 def rect(a,b):
  if not a or not b:return
  if len(a)*len(b)<=threshold:
   st['direct_pairs']+=len(a)*len(b)
   for x in a:
    for y in b:
     u=x+y
     if 0<=u<=N:
      q,r=divmod(u,B);sigma[q]^=weights[q&1,r]
   return
  if engine in ('2d-pairs','2d-grouped'):
   import crt2d
   st.update(crt2d.rectangle(a,b,N,B,weights,sigma,W=B*next(p for p in (7,11,13,17,19,23,29,31) if B%p),horizontal='pairs' if engine=='2d-pairs' else 'grouped'));return
  st['bulk_rectangles']+=1
  sb=slices(b,B)
  for r,(l,A) in slices(a,B).items():
   for s,(k,D) in sb.items():
    carry,t=divmod(r+s,B);base=l+k+carry
    if not (weights[0,t] or weights[1,t]):continue
    z=parity_product(A,D,engine)
    lo=max(0,-base);hi=min(len(z),(N-t)//B-base+1)
    if hi>lo:
     ix=np.flatnonzero(z[lo:hi])+lo+base
     sigma[ix]^=weights[ix&1,t]
    st['polynomial_products']+=1;st['polynomial_output_coefficients']+=len(z)
 root=math.isqrt(N);a=[x*x for x in range(1,root+1,2)]
 for k in (4,2):rect(a,[k*y*y for y in range(1,math.isqrt(N//k)+1)])
 # Compare a^2 and 4*b^2. The common coordinate split partitions
 # the admissible negative form into disjoint convolution rectangles.
 AA=[a*a for a in range(1,math.isqrt(2*N)+1,2)]
 DD=[4*b*b for b in range(1,math.isqrt(2*N)//2+1)]
 def restricted(A,D,lo,hi):
  if not A or not D:return
  if len(A)*len(D)<=threshold or hi-lo<=1:
   for x in A:
    for y in D[:bisect_right(D,x)]:
     u=x-y//2
     if u<=N:q,r=divmod(u,B);sigma[q]^=weights[q&1,r];st['restricted_leaf_pairs']+=1
   return
  mid=(lo+hi)//2;ia=bisect_left(A,mid);ib=bisect_left(D,mid)
  rect(A[ia:],[-y//2 for y in D[:ib]])
  restricted(A[:ia],D[:ib],lo,mid);restricted(A[ia:],D[ib:],mid,hi)
 restricted(AA,DD,0,2*N+1)
 return sigma,st

def generate(N,B=15,R=3,kind='rows',oracle='log',T=2048,large_factor=512,threshold=2048,engine="carryless"):
 if N<32:return old.reference(N),{}
 if B<2 or not (1<=R<=B):raise ValueError("invalid block or radius")
 if engine.startswith("2d-") and (N+1)%B:
  padded=((N+1+B-1)//B)*B-1
  p,info=generate(padded,B,R,kind,oracle,T,large_factor,threshold,engine);p=[x for x in p if x<=N];info.update(N=N,padded_N=padded,primes=len(p));return p,info
 start=time.perf_counter();root=math.isqrt(N);small=old.reference(root)
 W=B*max(1,min(large_factor,8*(root+1)//B));
 if W>8*(root+1):return old.reference(N),dict(seed_only=True)
 end=min(N,((max(root,B if kind.startswith('wheel-') else 0)//W)+1)*W-1)
 primes=old.reference(end)
 if end==N:return primes,dict(seed_only=True)
 if oracle=='probe':
  if kind!='wheel-rows':raise ValueError('probe requires wheel-rows')
  import completion
  ww,plans=completion.systems(B,R)
 elif kind=='rows':_,_,_,ww=old.row_system(B,R)
 elif kind=='odd':_,ww,_=old.odd_system(B,R)
 else:ww,dec,widths,_,full=old.context_system(B,R,kind)
 if oracle=='rank' and (not kind.startswith('wheel-') or not all(full)):
  raise ValueError('rank mode requires bijective wheel contexts')
 if kind in ('rows','odd'):
  table=old.make_table(ww,R);dec=[lambda s:table.get(s,())]*2;ww=[ww,ww]
 if max(max(x) for x in ww)>=2**64:raise ValueError("syndrome exceeds 64-bit finite storage")
 t1=time.perf_counter();sigma,st=bulk_syndromes(N,B,ww,threshold,engine);t2=time.perf_counter()
 def toggle(u):q,r=divmod(u,B);sigma[q]^=np.uint64(ww[q&1][r])
 def squares(p):
  for a in range(3,math.isqrt(N//p)+1,2):toggle(a*a*p);st['square_corrections']+=1
 for p in small:
  if p==2:continue
  squares(p);pe=p*p
  while pe<=N:
   for a in range(1,math.isqrt(N//pe)+1,2):toggle(a*a*pe);st['power_corrections']+=1
   pe*=p
 for p in primes:
  if p>root:squares(p)
 t3=time.perf_counter();bounds=[min(N,x+W-1) for x in range(end+1,N+1,W)]
 if oracle=='probe':counts,info={},dict(boundaries=0,rank_widths=[p[2] for p in plans])
 elif oracle=='rank':counts,info={},dict(boundaries=0,rank_widths=widths)
 elif oracle=='log':counts,info=batch_log_count(N,bounds,small,T)
 else:
  c=old.LehmerCount(small,root);counts={x:c.pi(x) for x in bounds};info=dict(boundaries=len(bounds))
 t4=time.perf_counter();last=len(primes)
 for lo,hi in zip(range(end+1,N+1,W),bounds):
  if oracle=='probe':
   found=[v for q in range(lo//B,hi//B+1) for v in completion.decode(q,B,N,int(sigma[q]),ww,plans,small,st)]
   primes.extend(found)
   for p in found:squares(p)
   continue
  found=[q*B+r for q in range(lo//B,hi//B+1) for r in dec[q&1](int(sigma[q])) if q*B+r<=hi]
  if oracle=="rank":
   st["rank_blocks"]+=1;primes.extend(found)
   for p in found:squares(p)
   continue
  actual=counts[hi]-last
  assert len(found)<=actual,(lo,hi,len(found),actual)
  if len(found)!=actual:
   st['fallback_blocks']+=1;found=[u for u in range(lo|1,hi+1,2) if all(u%p for p in small if p*p<=u)]
   assert len(found)==actual
  else:st['certified_blocks']+=1
  primes.extend(found);last=counts[hi]
  for p in found:squares(p)
 t5=time.perf_counter()
 return primes,dict(N=N,B=B,R=R,kind=kind,oracle=oracle,primes=len(primes),setup_ms=1000*(t1-start),bulk_ms=1000*(t2-t1),correction_ms=1000*(t3-t2),count_ms=1000*(t4-t3),decode_ms=1000*(t5-t4),total_ms=1000*(t5-start),**info,**st)

def verify():
 rng=random.Random(7412);tests=Counter()
 for i in range(1000):
  u=rng.randrange(1,2**30);T=rng.choice([16,64,127,256,1024,4096]);assert exact_bucket(u,T)==pow(u,T).bit_length()-1;tests["certified bucket tests"]+=1
 for n,m in [(1,1),(3,7),(33,91),(256,256),(300,600),(1024,1024)]:
  for _ in range(20):
   a=np.array([rng.randrange(2) for _ in range(n)],np.uint8);b=np.array([rng.randrange(2) for _ in range(m)],np.uint8)
   expected=np.convolve(a.astype(np.int64),b.astype(np.int64))%2
   for engine in ("carryless","gmp"):
    assert np.array_equal(parity_product(a,b,engine),expected);tests[engine+" products"]+=1
 for n in (33,257,1000):
  a=np.array([rng.randrange(100) for _ in range(n)]);b=a[::-1]
  assert np.array_equal(mul(a,b,2*n-1),np.convolve(a,b)%P);tests['NTT products']+=1
 for n in [64,127,255,997,4095,16384]:
  ref=old.reference(n);ps=old.reference(math.isqrt(n));pts=list(range(math.isqrt(n),n+1,max(1,n//40)))+[n]
  got,_=batch_log_count(n,pts,ps,64)
  assert all(got[x]==bisect_right(ref,x) for x in pts),(n,got);tests['exact count boundaries']+=len(set(pts))
 for N in [100,137,255,1023,4095,8191,16384]:
  for B,R in [(7,1),(15,2),(15,3)]:
   for oracle in ('log','lehmer'):
    a,_=generate(N,B,R,'rows',oracle,64,16,128);assert a==old.reference(N),(N,B,R,oracle);tests['prime configurations']+=1
 for N in (255,997,4095,8191):
  for engine in ('2d-pairs','2d-grouped'):
   a,_=generate(N,15,3,'rows','log',64,16,128,engine);assert a==old.reference(N),(N,engine);tests['2d prime configurations']+=1
 return dict(tests)

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--verify',action='store_true');ap.add_argument('--limit',type=int,default=65535);ap.add_argument('--block',type=int,default=15);ap.add_argument('--radius',type=int,default=3);ap.add_argument('--kind',default='rows',choices=['rows','odd','wheel-rows','wheel-odd']);ap.add_argument('--oracle',default='log',choices=['log','lehmer','rank','probe']);ap.add_argument('--T',type=int,default=2048);ap.add_argument('--threshold',type=int,default=2048);ap.add_argument('--engine',choices=['carryless','gmp','2d-pairs','2d-grouped'],default='carryless');ap.add_argument('--large-factor',type=int,default=512);ap.add_argument('--check',action='store_true');ap.add_argument('--output');args=ap.parse_args()
 if args.verify:print(json.dumps(verify()),flush=True);return
 p,stats=generate(args.limit,args.block,args.radius,args.kind,args.oracle,args.T,large_factor=args.large_factor,threshold=args.threshold,engine=args.engine)
 if args.check:assert p==old.reference(args.limit)
 print(json.dumps(stats),flush=True)
 if args.output:Path(args.output).write_text('\n'.join(map(str,p))+'\n')
if __name__=='__main__':main()
