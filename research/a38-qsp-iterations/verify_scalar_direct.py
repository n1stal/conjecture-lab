#!/usr/bin/env python3
"""Exact direct-Horner finite FPI orbit, independently replayable.
Uses Euclidean floor division, matching Lean's integer definitions.
The source proof bounds the actual infinite sine/cosine series tails
after degree 600/601 and all rounding errors for |argument| <=8.
"""
from math import factorial
from pathlib import Path
import sys
S,C,D=534000,928711,1071289
assert S*S+C*C==D*D and 3*S*S<C*C
A_num=(3*S*D*D-4*S**3)*D**4
b_num=2*S*C**6
d_num=2*(S*C**6+3*S**3*C**4)
den=D**7
Q=10**700
Q2=Q*Q
Q3=Q2*Q
N=554
assert 2*Q*8**602<factorial(602)
assert 2*Q*8**603<factorial(603)
assert 16*65**6+2<10**13
assert 10**576<Q
A,b,d=(n*Q//den for n in (A_num,b_num,d_num))
assert 0<A<Q and 0<b<Q and 0<d<2*Q

def trig(p):
    assert abs(p)<=8*Q
    pp=p*p
    hs=hc=Q
    for k in range(299,-1,-1):
        hs=Q+(-hs*pp)//(Q2*(2*k+2)*(2*k+3))
        hc=Q+(-hc*pp)//(Q2*(2*k+1)*(2*k+2))
    return p*hs//Q,hc

E=u=w=0
points=[(E,u,w)]
trigs=[]
for n in range(N):
    args=(E,u,w,E-w)
    assert max(map(abs,args))<=8*Q
    (sE,cE),(su,cu),(sw,cw),(sa,ca)=(trig(p) for p in args)
    trigs.append(((sE,cE),(su,cu),(sw,cw),(sa,ca)))
    F3=su*(Q+cu)*ca*(Q+cw)//(4*Q3)
    F2=(su*su*(Q+cw)*sa+Q*(Q+cu)*sw*ca)//(2*Q3)
    E,u,w=E+A-sE,u+b-F3,w+d-F2
    points.append((E,u,w))
    if (n+1)%100==0 or n+1 in (548,N):
        print('step',n+1,'E,u,w scaled 10^24',*(v*10**24//Q for v in (E,u,w)),flush=True)
assert 10*u>64*Q
print('PASS all 554 argument bounds and exact endpoint u>6.4',flush=True)
print('target numerators and denominator',A_num,b_num,d_num,den,flush=True)
print('Q exponent 700; endpoint top numerator',u,flush=True)

if '--emit-lean' in sys.argv:
    out=Path(sys.argv[sys.argv.index('--output-dir')+1]).resolve() if '--output-dir' in sys.argv else Path(__file__).resolve().parent/'lean'
    out.mkdir(parents=True,exist_ok=True)
    chunk=16
    modules=[]
    for start in range(0,N,chunk):
        end=min(start+chunk,N)
        module=f'FPICert{start//chunk:02d}'
        parent=modules[-1] if modules else 'FPIErrorOrbit'
        modules.append(module)
        lines=['module',f'public import {parent}','','@[expose] public section',
               'namespace A38FPI','set_option maxRecDepth 20000',
               'set_option exponentiation.threshold 1000','set_option maxHeartbeats 0','set_option linter.unusedSimpArgs false','']
        if start==0:
            lines+=['def point000 : IState := izero',
                    'theorem reach000 : intOrbit 0=point000 := rfl',
                    'theorem safe_prefix000 : ∀ j<0,Safe (intOrbit j) := by omega','']
        for n in range(start,end):
            a,b,c=points[n+1]
            cur=f'point{n:03d}'
            nxt=f'point{n+1:03d}'
            lines += [f'def {nxt} : IState := ⟨{a},{b},{c}⟩',
                      f'theorem safe{n:03d} : Safe {cur} := by decide +kernel']
            trig_names=[]
            for suffix,arg,sc in zip('EUWT',(cur+'.E',cur+'.u',cur+'.w',f'({cur}.E-{cur}.w)'),trigs[n]):
                nm=f'trig{n:03d}{suffix}'
                trig_names.append(nm)
                sn,cs=sc
                lines += [f'theorem {nm} : trigApprox {arg}=⟨{sn},{cs}⟩ := by decide +kernel']
            lines += [f'theorem jump{n:03d} : intStep {cur}={nxt} := by',
                      '  simp only [intStep,'+','.join(trig_names)+']',
                      '  decide +kernel',
                      f'theorem reach{n+1:03d} : intOrbit {n+1}={nxt} := by',
                      f'  rw [intOrbit_succ,reach{n:03d},jump{n:03d}]',
                      f'theorem safe_prefix{n+1:03d} : ∀ j<{n+1},Safe (intOrbit j) :=',
                      f'  safe_extend {n} safe_prefix{n:03d} (by rw [reach{n:03d}];exact safe{n:03d})','']
        if end==N:
            lines += [f'theorem winding_integer : 10*(intOrbit {N}).u>64*Q := by',
                      f'  rw [reach{N:03d}]',
                      '  decide +kernel','#print axioms winding_integer','#print axioms safe_prefix554','']
        else:
            lines += [f'#print axioms reach{end:03d}',f'#print axioms safe_prefix{end:03d}','']
        lines+=['end A38FPI','']
        (out/(module+'.lean')).write_text(chr(10).join(lines))
    (out/'CERT_ORDER.txt').write_text(chr(10).join(modules)+chr(10))
    print('Emitted',len(modules),'modules,',N,'steps,',4*N,'cached exact trigonometric pairs')
