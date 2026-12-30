# Exact, dependency-free; tests positive definiteness by symmetric fraction-free Bareiss elimination.
from fractions import Fraction as F
import itertools
def G(N):
    d=N-3
    a=[(d+j)//3 for j in range(3)]
    p=F(1)
    for k in a: p*=F((k+1)**(k+1),k**k)
    return p/F(N,d)**d
miss=[N for N in range(6,20) if G(N)<=max(F(400*N**3,11449),F(N**3-5*N,27))]
assert miss==[7,8]
for N,want in [(7,44),(8,128)]:
    tested=0; q=G(N)/N
    for w in itertools.product((0,1),repeat=N):
        runs=1+sum(a!=b for a,b in zip(w,w[1:]))
        m=runs-((runs+1)%2)
        if m<5: continue
        K=[[int(i<j and w[i] and not w[j])-int(j<i and w[j] and not w[i]) for j in range(N)] for i in range(N)]
        row=list(map(sum,K))
        # L=N*P K P = N*K - K*11^T - 11^T*K, using skew symmetry.
        L=[[N*K[i][j]-row[i]+row[j] for j in range(N)] for i in range(N)]
        M=[[int(i==j)*q.numerator*N*N-q.denominator*sum(a*b for a,b in zip(L[i],L[j])) for j in range(N)] for i in range(N)]
        # By Sylvester, all leading minors positive iff M positive definite.
        prev=1
        for k in range(N):
            pivot=M[k][k]; assert pivot>0
            for i in range(k+1,N):
                for j in range(k+1,N):
                    v=pivot*M[i][j]-M[i][k]*M[k][j]
                    assert v%prev==0
                    M[i][j]=v//prev
            prev=pivot
        tested+=1
    assert tested==want
    print(N,'PASS',tested,'q',q)
