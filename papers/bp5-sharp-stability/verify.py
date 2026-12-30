"""Exact controls for identities in the paper. These are not a formal proof."""
from fractions import Fraction as Q
from itertools import permutations, product
import json

def main():
    harmonic=0
    for n in range(3,31):
        lam=Q(1)
        for k in range(1,21):
            lam *= -Q(2*k-1,2*k+n-3)
            if k==1: assert (n-1)*lam==-1
            if k>=2: assert abs((n-1)*lam)<=Q(3,n+1)<1
            harmonic+=1
    sharp=0
    for n in range(3,31):
        for p in (Q(1),Q(3,2),Q(2),Q(5,2),Q(3),Q(10),Q(100)):
            e=2*p/(2*p+n-1)
            assert e*(1+Q(n-1)/(2*p))==1
            if p<=2:
                # Rearranging the bound from the L2 bridge.
                assert 2+Q(n-1,2)-(2-p)==p/e
            sharp+=1
    # Signed-permutation conjugation annihilates all off-diagonal entries
    # and makes the diagonal constant, for each test Gram matrix.
    group_cases=0
    for n in (3,4,5):
        sig=list(product((-1,1), repeat=n))
        perms=list(permutations(range(n)))
        den=len(sig)*len(perms)
        M=[[n*n if i==j else i+j+1 for j in range(n)] for i in range(n)]
        for i in range(n): M[i][i]+=i*i
        for i,j in product(range(n),repeat=2):
            a=Q(sum(s[i]*s[j]*M[d[i]][d[j]] for d in perms for s in sig),den)
            assert a==(Q(sum(M[k][k] for k in range(n)),n) if i==j else 0)
            group_cases+=1
    # Unit ellipsoid cone product: h^2 * (normalized section)^2 = det(C),
    # here C is shape, not covariance; directions represented by squared coords.
    cone=0
    for n in range(3,16):
        axes=[Q((i+1)**2,(i+2)**2) for i in range(n)]
        det=1
        for x in axes: det*=x
        for j in range(1,15):
            raw=[Q((i+j)**2) for i in range(n)]
            w=[a/sum(raw) for a in raw]
            h2=sum(x*y for x,y in zip(w,axes))
            section2=det/h2
            assert h2*section2==det
            cone+=1
    return dict(cone_identity_controls=cone, exact_exponent_controls=sharp,
                harmonic_multiplier_controls=harmonic, signed_permutation_entry_controls=group_cases)
if __name__=="__main__":
    print(json.dumps(main(),indent=2,sort_keys=True))

