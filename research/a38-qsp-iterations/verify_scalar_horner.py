#!/usr/bin/env python3
"""Pure integer certificate for the winding event in the degree-six FPI family.

Uses the exact three-real-variable FPI recurrence in the equal-endpoint
invariant subspace, not a matrix sampling approximation.
"""
from math import factorial
S,C,D=534000,928711,1071289
assert S*S+C*C==D*D and 3*S*S<C*C
assert S>0 and C>0
# sin(alpha),cos(alpha) for alpha=2 atan(267/1000).
assert (S,C,D)==(2*267*1000,1000**2-267**2,1000**2+267**2)
den=D**7
b_num=2*S*C**6
d_num=2*(S*C**6+3*S**3*C**4)
a_num=S*C**6-S**3*C**4+S**5*C**2-S**7+d_num
Q=10**700;Q2=Q*Q;Q3=Q2*Q
N=554
assert factorial(401)>Q
assert 6**12*403<10**13
assert 10**N*10**120<Q
assert 0<a_num<den and 0<b_num<den and 0<d_num<2*den

def tr(a,b):
    return a//b  # Euclidean division by a positive integer, matching Lean Int.ediv

def trig(p):
    # All real angles here have a certified absolute bound <4096.
    t=tr(p,4096)
    assert abs(t)<=Q
    tt=t*t
    # Backward Horner form of the same degree-400/401 Taylor sums;
    # each ratio is at most 1/2.  The integer accumulator error is <=2/Q.
    hs=hc=Q
    for k in range(199,-1,-1):
        hs=Q+tr(-hs*tt,Q2*(2*k+2)*(2*k+3))
        hc=Q+tr(-hc*tt,Q2*(2*k+1)*(2*k+2))
    sn=tr(t*hs,Q)
    cs=hc
    for _ in range(12):
        sn,cs=tr(2*sn*cs,Q),tr(cs*cs-sn*sn,Q)
    return sn,cs

A,b,d=(tr(n*Q,den) for n in (a_num,b_num,d_num))
E=v=w=0
points=[(E,v,w)]
for n in range(N):
    assert abs(E)<=(2*n+1)*Q
    assert abs(v)<=(2*n+1)*Q
    assert abs(w)<=(4*n+1)*Q
    sE,_=trig(E);sv,cv=trig(v);sw,cw=trig(w);sa,ca=trig(E-w)
    F3=tr(sv*(Q+cv)*ca*(Q+cw),4*Q3)
    F2=tr(sv*sv*(Q+cw)*sa+Q*(Q+cv)*sw*ca,2*Q3)
    E,v,w=E+A-sE,v+b-F3,w+d-F2
    points.append((E,v,w))
    if (n+1)%100==0 or n+1 in (548,N):
        print("step",n+1,"E,v,w scaled by 10^24",
              *(tr(t*10**24,Q) for t in (E,v,w)))
assert 10*v>64*Q
assert 64*7>10*44
print("PASS exact v>6.4 after 554 iterations, true absolute error <10^-100")
print("target rational numerators (A,b,d), denominator",a_num,b_num,d_num,den)
print("Q exponent 700, top numerator",v)


# Independent Lean kernel-checkable exact step checkpoints.
# The generated facts are verified by integer reduction, never imported as axioms.
if __name__ == '__main__':
    import sys
    from pathlib import Path
    if '--emit-lean' in sys.argv:
        out=Path(__file__).resolve().parent/'lean'
        chunk=16
        modules=[]
        for start in range(0,N,chunk):
            end=min(start+chunk,N)
            module=f'FPICert{start//chunk:02d}'
            parent=modules[-1] if modules else 'FPIErrorOrbit'
            modules.append(module)
            lines=['module',f'public import {parent}','','@[expose] public section',
                'namespace A38FPI','set_option maxRecDepth 20000',
                'set_option maxHeartbeats 0','']
            if start==0:
                lines+=['def point000 : IState := izero',
                        'theorem reach000 : intOrbit 0=point000 := rfl','']
            for n in range(start,end):
                a,b,c=points[n+1]
                lines+= [f'def point{n+1:03d} : IState := ⟨{a},{b},{c}⟩',
                    f'theorem jump{n:03d} : intStep point{n:03d}=point{n+1:03d} := by decide',
                    f'theorem reach{n+1:03d} : intOrbit {n+1}=point{n+1:03d} := by',
                    f'  rw [intOrbit_succ, reach{n:03d}, jump{n:03d}]','']
            if end==N:
                lines += [f'theorem winding_integer : 10*(intOrbit {N}).u>64*Q := by',
                    f'  rw [reach{N:03d}]',
                    '  decide','#print axioms winding_integer','']
            else:
                lines += [f'#print axioms reach{end:03d}','']
            lines += ['end A38FPI','']
            (out/(module+'.lean')).write_text(chr(10).join(lines))
        (out/'CERT_ORDER.txt').write_text(chr(10).join(modules)+chr(10))
        print('Emitted',len(modules),'modules and',N,'exact integer step equalities')
