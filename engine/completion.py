"""Decode a punctured binary linear map by probing only systematic free lanes."""
from math import gcd
from finite_newton import row_system,select_context_rows,full_inverse

def systems(B,R):
    if B%2==0: raise ValueError('odd wheel required')
    _,_,T,raw=row_system(B,R)
    weights=[];plans=[]
    for phase in [0,1]:
        lanes=[r for r in range(B) if gcd(r,B)==1 and (phase+r)%2]
        rows=select_context_rows(raw,len(T),lanes)
        if len(rows)>64: raise ValueError('too many channels')
        w=[0]*B
        piv=[]; free=[]; basis={}
        for r in lanes:
            x=w[r]=sum(((raw[r]>>i)&1)<<k for k,i in enumerate(rows))
            while x:
                h=x.bit_length()-1
                if h not in basis:
                    basis[h]=x;piv.append(r);break
                x^=basis[h]
            if not x:free.append(r)
        assert len(piv)==len(rows)
        plans.append((free,full_inverse(w,piv),len(rows)))
        weights.append(w)
    return weights,plans

def decode(q,B,N,sigma,weights,plans,small,stats):
    free,invert,_=plans[q&1]
    w=weights[q&1];extra=[]
    for r in free:
        n=q*B+r
        if n>N:continue
        stats['probes']+=1
        for p in small:
            if p*p>n:break
            if n%p==0:break
        else:
            p=None
        if p is None or p*p>n:
            sigma^=w[r];extra.append(r)
    pos=sorted(invert(sigma)+extra)
    assert all(q*B+r<=N for r in pos)
    return [q*B+r for r in pos]
