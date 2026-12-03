#!/usr/bin/env python3
"""Generate literal Lean row/inverse certificates from the pinned F3 rows."""
import json
from pathlib import Path
from verify_canonical import *
P=Path(__file__).resolve().parent;L=P/'lean'
D=json.loads((P/'canonical-3.json').read_text());Words=[word(s)for s in D['words']]
def vec(xs):return '!['+','.join(map(str,xs))+']'
def pack(row):
    row=[x%3 for x in row]
    return '('+str(sum(1<<j for j,x in enumerate(row)if x==1))+','+str(sum(1<<j for j,x in enumerate(row)if x==2))+')'
def inverse(M):
    n=len(M);A=[[x%3 for x in r]+[int(i==j)for j in range(n)]for i,r in enumerate(M)]
    for j in range(n):
        k=next(i for i in range(j,n)if A[i][j]);A[j],A[k]=A[k],A[j]
        d=pow(A[j][j],-1,3);A[j]=[(x*d)%3 for x in A[j]]
        for i in range(n):
            if i==j:continue
            d=A[i][j]
            if d:A[i]=[(x-d*y)%3 for x,y in zip(A[i],A[j])]
    assert all(A[i][:n]==[int(i==j)for j in range(n)]for i in range(n))
    return [r[n:]for r in A]
def planes(a):
    return '⟨'+','.join(str(sum(1<<i for i,x in enumerate(a)if x>>p&1))for p in range(4))+'⟩'
def lw(a,b):return '⟨'+planes(a)+','+planes(b)+'⟩'
def fail(a,b):
    es=[(i,j)for i,j,v in edges if (a[i]==b[j])!=(v==1)]
    assert len(es)==1
    return '('+','.join(map(str,es[0]))+')'
def pair(a,b,t,z):
    v=b.copy();v[12+t]=z
    return '⟨'+lw(a,b)+','+lw(a,v)+','+fail(a,b)+','+fail(a,v)+'⟩'
def single(a,b):return '⟨'+lw(a,b)+','+fail(a,b)+'⟩'
def decl(name,typ,ws,M,is_pair):
    assert len(ws)==len(M)==len(M[0])
    rows=vec(map(pack,M));inv=vec(map(pack,inverse(M)))
    w='![\n    '+',\n    '.join(ws)+'\n  ]'
    return f'''def {name} : {typ} where
  words:={w}
  rows:={rows}
  inv:={inv}
  tight:=by {'' if is_pair else 'unfold singleCheck; ' }decide +kernel
  matchRows:=by unfold squareMatches;decide +kernel
  inverse:=by unfold squareInverse;decide +kernel
'''
def head():
    return '''module
public import OrdinaryRankCore
@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
'''
modules=[]
for k in ('s','a','h'):
    gname='g'+k
    for start in range(0,64,8):
        mod=f'OrdExCol{k.upper()}{start//8}';modules.append(mod);s=head()
        for t in range(start,start+8):
            rs=D['blocker'][k][t];M=[];ws=[]
            for d,z in rs:
                a,b=Words[d];M.append(colrow(k,a,b,t,z));ws.append(pair(a,b,t,z))
            typ=f'ColCertH {t}' if k=='h' else f'ColCert {gname} {t}'
            s+=decl(f'col_{k}{t:02}',typ,ws,M,True)
        s+='end OrdinaryExcess\n';(L/f'{mod}.lean').write_text(s)
    mod=f'OrdExAnchor{k.upper()}';modules.append(mod);s=head();M=[];ws=[]
    for d in D['anchor'][k]:
        a,b=Words[d];M.append(anchorrow(k,a,b));ws.append(single(a,b))
    typ='AnchorCertH' if k=='h' else f'AnchorCert {gname}'
    s+=decl(f'anchor_{k}',typ,ws,M,False)+'end OrdinaryExcess\n'
    (L/f'{mod}.lean').write_text(s)
s='module\n'+''.join(f'public import {m}\n' for m in modules)+'''@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
'''
for k in ('s','a','h'):
    typ='ColCertH t' if k=='h' else f'ColCert g{k} t'
    s+=f'theorem allCols_{k}_exists(t:Bl):Nonempty ({typ}):=by\n  fin_cases t\n'
    s+=''.join(f'  · exact ⟨col_{k}{t:02}⟩\n'for t in range(64))
    s+=f'noncomputable def allCols_{k}(t:Bl):{typ}:=Classical.choice (allCols_{k}_exists t)\n'
s+='''theorem null_s(c:I→J→ℝ)(N:NullJoint gs c):∀x y,c x y=0:=
  no_null_joint gs allCols_s anchor_s c N
theorem null_a(c:I→J→ℝ)(N:NullJoint ga c):∀x y,c x y=0:=
  no_null_joint ga allCols_a anchor_a c N
theorem null_h(c:I→J→ℝ)(α:I→ℝ)(β:J→ℝ)(N:NullMarg c α β):
    (∀x y,c x y=0)∧(∀x,α x=0)∧∀y,β y=0:=
  no_null_marg allCols_h anchor_h c α β N
#print axioms null_s
#print axioms null_a
#print axioms null_h
end OrdinaryExcess
'''
(L/'OrdExAll.lean').write_text(s)
(L/'DATA-MODULES.txt').write_text('\n'.join(modules+['OrdExAll'])+'\n')
print(len(modules),'data chunks',sum((L/f'{m}.lean').stat().st_size for m in modules),'bytes')
