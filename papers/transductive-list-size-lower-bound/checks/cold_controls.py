from itertools import product,combinations
from functools import lru_cache
import random,math

if not __debug__:
    raise RuntimeError("Run diagnostics with assertions enabled (no -O).")
count_words=count_pairs=count_models=count_states=0
for L,n in [(2,2),(2,3),(2,4),(2,5),(3,2),(3,3),(3,4),(4,3)]:
  pairs=list(combinations(range(n),2))
  for a in product(range(1,L+1),repeat=len(pairs)):
    count_models+=1
    ban=dict(zip(pairs,a))
    words=[y for y in product(range(L+1),repeat=n)
           if all(not (y[i]==v and y[j]==1) for (i,j),v in ban.items())]
    count_words+=len(words)
    assert all(len({y[i] for y in words})==L+1 for i in range(n))
    for i,j in pairs:
      count_pairs+=1
      assert set((y[i],y[j]) for y in words)==set(product(range(L+1),repeat=2))-{(ban[i,j],1)}
    @lru_cache(None)
    def exact(prefix):
      global count_states
      count_states+=1
      i=len(prefix)
      assert any(y[:i]==prefix for y in words)
      if i==n:
        return 0
      possible=tuple(v for v in range(L+1) if any(y[:i+1]==prefix+(v,) for y in words))
      live=all(prefix[j]!=ban[j,i] for j in range(i))
      assert possible==tuple(v for v in range(L+1) if live or v!=1)
      full=min(max(int(v==omit)+exact(prefix+(v,)) for v in possible) for omit in range(L+1))
      if live:
        assert full>=1+min(exact(prefix+(v,)) for v in possible)
      else:
        assert full>=exact(prefix+(0,))
      return full
    @lru_cache(None)
    def restricted(i,dead):
      if i==n:return 0
      if dead>>i&1:return restricted(i+1,dead)
      return 1+min(restricted(i+1,dead|sum(1<<j for j in range(i+1,n) if ban[i,j]==v)) for v in range(L+1))
    assert exact(())>=restricted(0,0)
print("exhaustive models/realizable words/pair projections/full game prefixes",count_models,count_words,count_pairs,count_states)
rng=random.Random(3107)
checks=cases=0
for L in [2,3,5,8]:
  n=120
  for _ in range(10):
    rows=[[rng.randrange(1,L+1) for j in range(n)] for i in range(n)]
    masks=[[sum(1<<j for j in range(i+1,n) if rows[i][j]==v) for v in range(L+1)] for i in range(n)]
    m=3 if L>5 else 4
    for labels in product(range(L+1),repeat=m):
      live=(1<<n)-1
      chosen=[]
      for v in labels:
        if not live:break
        i=(live&-live).bit_length()-1
        chosen.append((i,v))
        direct=sum(1<<j for j in range(i+1,n) if all(rows[u][j]!=y for u,y in chosen))
        live ^= 1<<i
        live &= ~masks[i][v]
        assert live==direct
        checks+=1
      cases+=1
print("seeded fixed-path controls/cumulative live-mask steps",cases,checks)
for L in range(2,1001):
  alpha=1-3/(2*L)
  assert math.log(alpha)>=-6/L
print("log constant controls",999)
