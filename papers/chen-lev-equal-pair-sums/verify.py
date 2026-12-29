"""Checked via exact integers; requires only standard Python 3."""
from itertools import combinations, product
from collections import Counter
import json

H=(3,5,7,13,19,31)
R=15
B=301
digits=(0,3,5,7,8,10,12,13,16,19,21,24,26,29,31,32,34,35,37,38,39,40,42,43,44,45,47,48,50,51,52,53,55,56,57,58,60,61,63,64,65,66,68,69,70,71,73,74,76,77,79,82,84,87,89,92,95,96,98,100,101,103,105,108)
S=set(digits)
p=Counter(sum(g) for k in range(7) for g in combinations(H,k))
assert [p[n]-p[n-R]+p[n-2*R] for n in range(109)]==[int(n in S) for n in range(109)]
C=sorted(i for i in S if not i%2); D=sorted(S-set(C))
reps=lambda a: Counter(x+y for x,y in combinations(a,2))
r=reps(C)
assert len(C)==len(D)==32 and r==reps(D) and sum(r.values())==496
assert reps(C)!=reps([1]+D[1:])
assert {3,5,7}<=set(D) and 15 not in S
# Every nonzero one-digit step d except 5 has an isolated member;
# the small list is an alternative to printing 62 rows.
possible_centers=[38,34,7,32,3,5,12,43]
witnesses={d:next((s for s in possible_centers if s-d not in S and s+d not in S),None) for d in sorted(S-{0})}
assert {d for d,s in witnesses.items() if s is None}=={5}
assert {0,5,10}<=S and not {-5,15}&S
# Independently verify the full two-digit prefix via exact convolution:
# base B exceeds 2*max(S) so restricted sums can be accumulated digitwise.
conv=Counter(x+y for x in S for y in S)
sgn=Counter()
for x in S:
    for y in S:
        sgn[x+y]+=(-1)**y
assert all(sgn[n]==((-1)**(n//2) if n%2==0 and n//2 in S else 0) for n in range(217))
two=sorted({x+B*y for x in S for y in S}); A2=[i for i in two if i%2==0]; B2=[i for i in two if i%2==1]
assert reps(A2)==reps(B2)
s2=set(two)
# Every two-digit mixed support step has an isolated witness.
for x,y in product(S-{0},repeat=2):
    m=x+B*y
    assert 108 in s2 and 108+m not in s2 and 108-m not in s2
print(json.dumps(dict(H=H,degree=max(S),digits=digits,finite_cardinalities=[len(C),len(D)],
    finite_independent_pairs=496,two_digit_cardinalities=[len(A2),len(B2)],
    two_digit_distinct_index_pairs_per_set=len(A2)*(len(A2)-1)//2,one_digit_shift_witnesses=witnesses,
    two_digit_mixed_shifts_tested=63**2,mutation_rejected=True),indent=2))
