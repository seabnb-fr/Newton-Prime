"""Small decision-tree minimax and larger singleton-path witnesses."""
from functools import lru_cache
from itertools import combinations
from math import comb
def row(w,u):
 return sum(1<<j for j in range(1<<w) if (j&u)==u)
def game(w,t):
 N=1<<w
 words=[sum(1<<j for j in c) for d in range(t+1) for c in combinations(range(N),d)]
 yes=[sum(((x&row(w,u)).bit_count()%2)<<j for j,x in enumerate(words)) for u in range(N)]
 @lru_cache(None)
 def solve(mask,depth):
  n=mask.bit_count()
  if n<=1:return True
  if n>1<<depth:return False
  for y in yes:
   part=mask&y
   if part and part!=mask and solve(part,depth-1) and solve(mask^part,depth-1):return True
  return False
 full=(1<<len(words))-1
 return next(i for i in range(N+1) if solve(full,i))
for w in (1,2,3):
 for t in (1,2,3,7):
  if t>1<<w:continue
  cost=game(w,t)
  expect=2*w if t==2 else sum(comb(w,k) for k in range(t.bit_length()+1))
  assert cost==expect
  print('width, bound, minimax depth:',w,t,cost)
for w in range(1,9):
 rows=[row(w,u) for u in range(1<<w)]
 for T in range(1<<w):
  D=sum(1<<j for j in range(1<<w) if j&T==j)
  alt=1^D
  assert alt.bit_count()==(1<<T.bit_count())-1
  assert [i for i,r in enumerate(rows) if ((alt&r).bit_count()^(1&r))&1]==[T]
print('510 singleton-path alternatives passed')
