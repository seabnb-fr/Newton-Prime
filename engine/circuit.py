"""Finite gate-level backend. Formal Karatsuba over F2, scalar-extended at runtime.
The gate schedule has no data-dependent branches. It is not Chen's shear compiler.
"""
from functools import lru_cache
import numpy as np
from collections import Counter
uses=Counter()
@lru_cache(maxsize=24)
def schedule(n):
    assert n>0 and n&(n-1)==0
    gates=[]
    def gate(mul,a,b):
        gates.append((mul,a,b))
        return 2*n+len(gates)
    def add(a,b):
        return gate(False,a,b) if a and b else a or b
    def prod(x,y):
        if len(x)==1:return [gate(True,x[0],y[0])]
        h=len(x)//2
        a,b=x[:h],x[h:];c,d=y[:h],y[h:]
        u=prod(a,c);v=prod(b,d)
        mid=prod(list(map(add,a,b)),list(map(add,c,d)))
        z=u+[0]+v
        for i,m in enumerate(mid):z[h+i]=add(z[h+i],add(m,add(u[i],v[i])))
        return z
    out=prod(list(range(1,n+1)),list(range(n+1,2*n+1)))
    return gates,out

def execute(k,a,b):
    n=1<<(max(len(a),len(b))-1).bit_length()
    if n>512: raise ValueError('finite circuit cap 512')
    gates,out=schedule(n)
    uses[n]+=1
    v=[0]+list(map(int,a))+[0]*(n-len(a))+list(map(int,b))+[0]*(n-len(b))
    for op,i,j in gates:v.append(k.mul(v[i],v[j]) if op else v[i]^v[j])
    return np.array([v[i] for i in out[:len(a)+len(b)-1]],np.uint32)

if __name__=='__main__':
    import crt2d,bulk_newton as bulk
    k=crt2d.field();rng=np.random.default_rng(501)
    for d in range(10):
        n=1<<d
        a=rng.integers(0,65536,n,dtype=np.uint32)
        b=rng.integers(0,65536,n//2+1,dtype=np.uint32)
        assert np.array_equal(execute(k,a,b),k.poly(a,b))
        print(n,len(schedule(n)[0]),sum(g[0] for g in schedule(n)[0]),flush=True)
    uses.clear()
    k.poly=lambda a,b:execute(k,a,b)
    crt2d.plan.cache_clear()
    p,stats=bulk.generate(4094,15,3,'rows','log',128,threshold=128,engine='2d-grouped')
    assert uses and stats['vertical_inverses']>0 and p==bulk.old.reference(4094)
    print(stats,dict(uses))
