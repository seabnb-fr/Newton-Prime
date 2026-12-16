#!/usr/bin/env python3
"""Finite two-dimensional realization of the Chen/Harvey arithmetic layout.
All transforms use exact field arithmetic and a classical packed Karatsuba
backend, NOT the sharp formal circuit with sublinear logarithmic overhead.
"""
import ctypes as C, math, random
from collections import defaultdict, Counter
from functools import lru_cache
import numpy as np
import bulk_newton as bulk
import finite_newton as old
bulk.lib.field_product.argtypes=[bulk.u32,C.c_size_t,bulk.u32,C.c_size_t,bulk.u32,C.c_uint,C.c_uint32]
bulk.lib.field_product.restype=None

class Field:
 def __init__(self,k=16):
  self.k=k;self.order=(1<<k)-1;self.f=old.irreducible(k)
  factors=[];v=self.order
  for p in range(2,math.isqrt(v)+1):
   if v%p==0:
    factors.append(p)
    while v%p==0:v//=p
  if v>1:factors.append(v)
  self.q=next(a for a in range(2,1<<k) if all(old.gf_pow(a,self.order//p,k,self.f)!=1 for p in factors))
  self.logs=np.zeros(1<<k,np.int32);self.exps=np.zeros(2*self.order,np.uint32);v=1
  for i in range(self.order):
   self.logs[v]=i;self.exps[i]=self.exps[i+self.order]=v;v=old.gf_mul(v,self.q,k,self.f)
  assert v==1 and len(set(map(int,self.exps[:self.order])))==self.order
 def mul(self,a,b):return 0 if not a or not b else int(self.exps[int(self.logs[a])+int(self.logs[b])])
 def vmul(self,a,b):
  a=np.asarray(a,np.uint32);b=np.asarray(b,np.uint32)
  return np.where((a!=0)&(b!=0),self.exps[self.logs[a]+self.logs[b]],0).astype(np.uint32)
 def inv(self,x):
  assert x;return int(self.exps[(-int(self.logs[x]))%self.order])
 def poly(self,a,b):
  a=np.ascontiguousarray(a,np.uint32);b=np.ascontiguousarray(b,np.uint32)
  if not len(a) or not len(b):return np.zeros(0,np.uint32)
  c=np.zeros(len(a)+len(b)-1,np.uint32)
  bulk.lib.field_product(a,len(a),b,len(b),c,self.k,self.f);return c

@lru_cache(maxsize=1)
def field():return Field(16)
class Plan:
 def __init__(self,L):
  self.L=L;self.K=field();K=self.K
  assert 1<=L<=K.order, 'finite field does not have enough distinct points'
  j=np.arange(2*L,dtype=np.int64);v=j*(j-1)//2
  self.chirp=K.exps[v%K.order];self.ichirp=K.exps[(-v)%K.order]
  # H(t)=product_i(1+q^i*t); balanced product tree.
  factors=[np.array([1,K.exps[i]],np.uint32) for i in range(L)]
  while len(factors)>1:
   factors=[K.poly(factors[i],factors[i+1]) if i+1<len(factors) else factors[i] for i in range(0,len(factors),2)]
  self.H=factors[0]
  G=self.H[::-1];der=G[1:]*(np.arange(1,L+1,dtype=np.uint32)&1)
  values=self.evaluate(der);assert np.all(values)
  self.denom=K.exps[(-K.logs[values])%K.order]
 def evaluate(self,c):
  c=np.asarray(c,np.uint32);n=len(c);assert 0<n<=self.L
  u=self.K.vmul(c,self.ichirp[:n])[::-1]
  z=self.K.poly(u,self.chirp[:self.L+n-1]);return self.K.vmul(z[n-1:n-1+self.L],self.ichirp[:self.L])
 def interpolate(self,y):
  d=self.K.vmul(y,self.denom);u=self.evaluate(d)
  return self.K.poly(self.H,u)[:self.L][::-1].copy()
@lru_cache(maxsize=32)
def plan(L):return Plan(L)

def rectangle(a,b,N,B,weights,sigma,W=None,pack=8,horizontal='grouped'):
 """Accumulate weighted syndromes of a rectangular sum set. The requested
 interval [0,N] must be a union of complete B-blocks (zero padding outside).
 Each input list is a set/multiset of signed integer exponents.
 """
 if not a or not b:return Counter()
 assert (N+1)%B==0 and 2*pack-2<field().k
 W=W or B*7;assert W%B==0;J=W//B;K=field();weights=np.asarray(weights,np.uint64)
 planes=1 if np.array_equal(weights[0],weights[1]) else 2
 S=max(1,max(int(x).bit_length() for x in weights.flat));st=Counter()
 def columns(xs):
  base=min(xs)//W*W;cols=defaultdict(dict);maxp=0
  for x in xs:
   u,v=divmod(x-base,W);p,d=divmod(u,pack);cols[v][p]=cols[v].get(p,0)^(1<<d);maxp=max(maxp,p)
  return base,{v:np.array([col.get(p,0) for p in range(maxp+1)],np.uint32) for v,col in cols.items()},maxp+1
 ba,A,na=columns(a);bb,D,nb=columns(b);shift=(ba+bb)//B
 L=1<<(na+nb-2).bit_length();pl=plan(L)
 EA={v:pl.evaluate(c) for v,c in A.items()};ED={v:pl.evaluate(c) for v,c in D.items()}
 H={}
 def add(h,plane,bit,z):
  key=h,plane,bit
  if key in H:H[key]^=z
  else:H[key]=z.copy()
 if horizontal=='pairs':
  # Equivalent schoolbook horizontal polynomial product, compressed before
  # inverse transforms, with vectorized evaluation-point multiplication.
  for v,x in EA.items():
   for vv,y in ED.items():
    h,t=divmod(v+vv,B)
    if not (weights[0,t] or weights[1,t]):continue
    z=K.vmul(x,y);st['horizontal_pair_products']+=1
    for p in range(planes):
     v0=int(weights[p,t])
     while v0:
      bit=(v0&-v0).bit_length()-1;v0&=v0-1;add(h,p,bit,z)
 else:
  # The actual grouped horizontal layout: for each occupied r, form
  # binary-weighted right columns indexed by j', carry, plane, channel.
  for r in sorted({v%B for v in EA}):
   left=np.zeros((J,L),np.uint32)
   for v,x in EA.items():
    j,rr=divmod(v,B)
    if rr==r:left[j]^=x
   agg={}
   for vv,y in ED.items():
    jj,s=divmod(vv,B);carry,t=divmod(r+s,B)
    for p in range(planes):
     word=int(weights[p,t])
     while word:
      bit=(word&-word).bit_length()-1;word&=word-1;key=carry,p,bit
      if key not in agg:agg[key]=np.zeros((J,L),np.uint32)
      agg[key][jj]^=y
   for (carry,p,bit),right in agg.items():
    Z=np.zeros((2*J-1,L),np.uint32)
    for i in range(L):
     if np.any(left[:,i]) and np.any(right[:,i]):Z[:,i]=K.poly(left[:,i],right[:,i]);st['horizontal_field_products']+=1
    for j,z in enumerate(Z):
     if np.any(z):add(j+carry,p,bit,z)
 for (h,p,bit),values in H.items():
  if not np.any(values):continue
  coeff=pl.interpolate(values);st['vertical_inverses']+=1
  for i,x in enumerate(coeff):
   word=int(x);assert word < 1<<(2*pack-1)
   while word:
    d=(word&-word).bit_length()-1;word&=word-1;q=shift+(i*pack+d)*J+h
    if 0<=q<len(sigma) and (planes==1 or (q&1)==p):sigma[q]^=np.uint64(1<<bit)
 st['crt2d_rectangles']+=1;st['vertical_forwards']+=len(A)+len(D);st['vertical_length_sum']+=L
 return st

def verify():
 rng=random.Random(7412);st=Counter();K=field()
 for n,m in [(1,1),(3,7),(15,19),(70,75)]:
  for _ in range(10):
   a=[rng.randrange(1<<K.k) for _ in range(n)];b=[rng.randrange(1<<K.k) for _ in range(m)];c=[0]*(n+m-1)
   for i,x in enumerate(a):
    for j,y in enumerate(b):c[i+j]^=K.mul(x,y)
   assert list(K.poly(a,b))==c;st['field products']+=1
 for L in (1,2,4,8,16,32,64,128):
  pl=plan(L)
  for _ in range(10):
   a=np.array([rng.randrange(1<<K.k) for _ in range(L)],np.uint32);z=pl.evaluate(a)
   expected=[0]*L
   for i in range(L):
    for j,x in enumerate(a):expected[i]^=K.mul(int(x),int(K.exps[(i*j)%K.order]))
   assert list(z)==expected;assert np.array_equal(pl.interpolate(z),a);st['geometric roundtrips']+=1
 for B,W in [(3,15),(5,35),(15,105)]:
  for i in range(12):
   N=B*50-1;weights=[[rng.randrange(1<<5) for _ in range(B)] for _ in range(2)]
   if i%2:weights[1]=weights[0].copy()
   a=[rng.randrange(-2*W,3*W) for _ in range(15)];b=[rng.randrange(-2*W,3*W) for _ in range(13)]
   expected=np.zeros(N//B+1,np.uint64)
   for x in a:
    for y in b:
     u=x+y
     if 0<=u<=N:q,r=divmod(u,B);expected[q]^=np.uint64(weights[q&1][r])
   for mode in ('pairs','grouped'):
    z=np.zeros_like(expected);rectangle(a,b,N,B,weights,z,W,horizontal=mode);assert np.array_equal(z,expected),(B,W,mode);st['2d '+mode+' rectangles']+=1
 return dict(st)
if __name__=='__main__':print(verify())
