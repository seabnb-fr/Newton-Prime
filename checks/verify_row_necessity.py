"""Verify row-necessity witnesses, including known exact weights.
Coordinates y are complements of local Newton indices. Row T is the monomial y^T.
"""
from itertools import combinations
from math import comb

def submasks(t):
    s=t
    while True:
        yield s
        if s==0:break
        s=(s-1)&t

def moments(s,w):
    out=0
    for y in s:
        for t in submasks(y):out^=1<<t
    return out

def verify(max_w=8):
    cube_checks=padding_checks=0
    for w in range(1,max_w+1):
        W=1<<w
        for T in range(1,W):
            cube=set(submasks(T)); k=T.bit_count(); h=len(cube)//2
            a=set(sorted(cube)[:h]); b=cube-a
            assert moments(a,w)^moments(b,w)==1<<T
            cube_checks+=1
            outside=[i for i in range(W) if i not in cube]
            for s in range(h,W//2+1):
                pad=set(outside[:s-h]); A=a|pad; B=b|pad
                assert len(A)==len(B)==s and A^B==cube
                padding_checks+=1
        assert moments({0},w)==1
        # Directly check uniqueness of the adaptive pair decoder's fixed high rows.
        if w<=7:
            rows=[T for T in range(W) if 1<=T.bit_count()<=2]
            columns=[sum((int(T&y==T)<<i) for i,T in enumerate(rows)) for y in range(W)]
            syndromes={columns[a]^columns[b] for a,b in combinations(range(W),2)}
            assert len(syndromes)==comb(W,2)
    print('Single-row cube witnesses:',cube_checks)
    print('Exact-weight padded witnesses:',padding_checks)
    print('Full first+second-row pair decoding checked through w=7')
if __name__=='__main__':verify()
