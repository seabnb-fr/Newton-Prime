#!/usr/bin/env python3
"""Finite checks of the carry-aware Newton channel identity, code transfer, and a worked arithmetic example.
These are not tests of the imported asymptotically fast convolution circuit.
"""
from collections import defaultdict, Counter
from math import isqrt, comb
from random import Random
from optimal_newton import row_system, odd_system, make_table, reference, LegendreCount, generate

def poly_xor(a,b):
    z=0
    while a:
        i=(a&-a).bit_length()-1; a&=a-1; z^=b<<i
    return z

def carry_channels(f,g,B,weights):
    # group each polynomial by its residues; no dense target convolution here
    A=[0]*B; C=[0]*B
    for i in f: A[i%B]^=1<<(i//B)
    for i in g: C[i%B]^=1<<(i//B)
    out=defaultdict(int)
    for r,a in enumerate(A):
        if not a:continue
        for s,b in enumerate(C):
            if not b:continue
            p=poly_xor(a,b)<<((r+s)//B); omega=weights[(r+s)%B]
            while p:
                q=(p&-p).bit_length()-1;p&=p-1;out[q]^=omega
    return dict((q,v) for q,v in out.items() if v)

def reference_channels(f,g,B,weights):
    out=defaultdict(int)
    for n in f:
        for k in g:out[(n+k)//B]^=weights[(n+k)%B]
    return dict((q,v) for q,v in out.items() if v)

def verify_carry():
    rng=Random(7412); n=0
    for B in (7,8,15,16,30,31,63,105,127,255):
        for R in (1,2,3):
            _,_,_,raw=row_system(B,R); _,odd,_=odd_system(B,R)
            for k in range(25):
                f=rng.sample(range(3*B),min(20,3*B));g=rng.sample(range(4*B),min(24,4*B))
                for W in (raw,odd):
                    assert carry_channels(f,g,B,W)==reference_channels(f,g,B,W)
                    n+=1
    return n

def worked():
    B=15;lo=1005;hi=1019;R=3
    _,_,T,weights=row_system(B,R); table=make_table(weights,R)
    forms=Counter(); terms=[[],[],[]]; syndrome=0
    def hit(u,k):
        nonlocal syndrome
        if lo<=u<=hi:terms[k].append(u);forms[u]+=1;syndrome^=weights[u-lo]
    for a in range(1,isqrt(hi)+1,2):
        for k,coef in enumerate((4,2)):
            for b in range(1,isqrt((hi-a*a)//coef)+1):hit(a*a+coef*b*b,k)
    for a in range(3,isqrt(2*hi)+1,2):
        for b in range(1,a//2+1):hit(a*a-2*b*b,2)
    h=syndrome; correction=[]
    for p in reference(lo-1):
        if p==2:continue
        e=1;pe=p
        while pe<=hi:
            for a in range(1,isqrt(hi//pe)+1,2):
                if (e>1 or a>1) and lo<=a*a*pe<=hi:
                    u=a*a*pe;correction.append((u,a,p,e));syndrome^=weights[u-lo]
            e+=1;pe*=p
    count=LegendreCount(reference(isqrt(hi)))
    expected=count.pi(hi)-count.pi(lo-1)
    decoded=[lo+r for r in table.get(syndrome,())]
    assert len(decoded)==expected
    assert decoded==[p for p in reference(hi) if p>=lo]
    print('WORKED EXAMPLE',lo,hi,'row masks',T)
    print('quadratic lists',terms)
    print('quadratic syndrome (bit i = row T[i])',h,format(h,'011b'))
    print('corrections (u,a,p,e)',correction)
    print('corrected syndrome',syndrome,format(syndrome,'011b'))
    print('nonzero complemented masks',[t for i,t in enumerate(T) if syndrome>>i&1])
    print('exact prefix counts',count.pi(lo-1),count.pi(hi),'decoded',decoded)
    return decoded
if __name__=='__main__':
    print('Carry-aware channel tests:',verify_carry())
    worked()
    p,stats,meta=generate(2**20-1,105,4,'wheel-rows',512,'lehmer')
    assert p==reference(2**20-1)
    print('End-to-end independent recheck:',len(p),'primes;',dict(stats))
    print('PASS')
