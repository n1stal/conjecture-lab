from pathlib import Path
from itertools import permutations
from math import lcm,gcd
from fractions import Fraction as F
out=Path.cwd()
P=list(permutations(range(5)));ix={p:i for i,p in enumerate(P)};N=120
def arr(xs):return '#['+','.join(map(str,xs))+']'
def nested(xs):return '#[\n  '+',\n  '.join(arr(x) for x in xs)+']'
head="""namespace Pancake
open scoped BigOperators Matrix ComplexOrder
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
"""
data="import SignedOrbit\nimport SignedFlip\n"+head
group={}
for name,pairs in [('A',[(0,1),(2,3)]),('B',[(0,1),(3,4)])]:
 labels=[]
 for g in range(4):
  e=list(range(5))
  for a,(x,y) in enumerate(pairs):
   if g>>a&1:e[x],e[y]=e[y],e[x]
  labels.append(e)
 visited=set(); orbit=[]
 for p in P:
  if p in visited:continue
  Ps=[tuple(e[x] for x in p) for e in labels]
  assert len(set(Ps))==4
  visited.update(Ps)
  orbit.append([ix[x] for x in Ps])
 assert len(orbit)==30
 back={p:(i,g) for i,row in enumerate(orbit) for g,p in enumerate(row)}
 group[name]=orbit
 data+=f"""
def orbitLabel{name}Data : Array (Array ℕ) := {nested(labels)}
def orbitLabel{name} (g:Fin 4)(l:Fin 5) : Fin 5 := Fin.ofNat 5 ((orbitLabel{name}Data[g.val]!).getD l.val 0)
theorem orbitLabel{name}_bijective : ∀g,Function.Bijective (orbitLabel{name} g) := by
  intro g
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  have h : ∀g:Fin 4,∀ i j:Fin 5,orbitLabel{name} g i=orbitLabel{name} g j → i=j := by decide +kernel
  exact h g
noncomputable def orbitLabelPerm{name} (g:Fin 4) : Perm 5 := tablePerm orbitLabel{name} orbitLabel{name}_bijective g
def orbitIdx{name}Data : Array (Array ℕ) := {nested(orbit)}
def orbitIdx{name} (p:Fin 30×Fin 4) : Fin 120 :=
  Fin.ofNat 120 ((orbitIdx{name}Data[p.1.val]!).getD p.2.val 0)
def orbitBack{name}Data : Array (ℕ×ℕ) := #[{','.join(f'({back[i][0]},{back[i][1]})' for i in range(120))}]
def orbitBack{name} (p:Fin 120):Fin 30×Fin 4 :=
 (Fin.ofNat 30 (orbitBack{name}Data[p.val]!).1,Fin.ofNat 4 (orbitBack{name}Data[p.val]!).2)
theorem orbitIdx{name}_bijective : Function.Bijective orbitIdx{name} := by
  have hl:∀p:Fin 30×Fin 4,orbitBack{name} (orbitIdx{name} p)=p := by decide +kernel
  have hr:∀p:Fin 120,orbitIdx{name} (orbitBack{name} p)=p := by decide +kernel
  exact ⟨(show Function.LeftInverse orbitBack{name} orbitIdx{name} from hl).injective,(show Function.RightInverse orbitBack{name} orbitIdx{name} from hr).surjective⟩
theorem orbitRel{name} : ∀(i:Fin 30)(g h:Fin 4)(l:Fin 5),
    signedTable5 (orbitIdx{name} (i,xor4 g h)) l=signedTable5 (orbitIdx{name} (i,h)) (orbitLabelPerm{name} g l) := by
  have hcheck : ∀(i:Fin 30)(g h:Fin 4)(l:Fin 5),
    signedTable5 (orbitIdx{name} (i,xor4 g h)) l=signedTable5 (orbitIdx{name} (i,h)) (orbitLabel{name} g l) := by decide +kernel
  exact hcheck
"""
for q in range(2,6):
 name='B' if q==3 else 'A'
 orbit=group[name]
 signs=[[(-1)**sum(x<q for x in p[:k]) for k in range(1,6)] for p in P]
 A=[[int(i==j)*4 for j in range(120)] for i in range(120)]
 for i,p in enumerate(P):
  for k in range(1,6):A[i][ix[p[:k][::-1]+p[k:]]]-=signs[i][k-1]
 data+=f"""
def orbitSign{q}Data : Array (Array ℤ) := {nested(signs)}
def orbitSign{q} (i:Fin 120) (k:Fin 5):ℤ := (orbitSign{q}Data[i.val]!).getD k.val 0
theorem orbitSign{q}_correct : ∀(i:Fin 120)(k:Fin 5),orbitSign{q} i k=if (∑ l:Fin 5,if (signedTable5 i l).val≤k.val then canonCharge {q} l else 0)=0 then 1 else -1 := by decide +kernel
theorem orbitCharge{q} : ∀(g:Fin 4)(l:Fin 5),canonCharge {q} (orbitLabelPerm{name} g l)=canonCharge {q} l := by
  have h:∀(g:Fin 4)(l:Fin 5),canonCharge {q} (orbitLabel{name} g l)=canonCharge {q} l := by decide +kernel
  exact h
"""
 for b in range(4):
  H=lambda g:(-1)**((b&g).bit_count())
  B=[[sum(H(g)*A[orbit[i][0]][orbit[j][g]] for g in range(4)) for j in range(30)] for i in range(30)]
  assert all(B[i][j]==B[j][i] for i in range(30) for j in range(30))
  # exact reconstruction independent sanity
  assert all(A[orbit[i][g]][orbit[j][h]]==A[orbit[i][0]][orbit[j][g^h]] for i in range(30) for j in range(30) for g in range(4) for h in range(4))
  B=[list(map(F,row)) for row in B]; rows=[]; weights=[]
  for k in range(30):
   p=B[k][k]
   if not p:
    assert all(B[k][i]==0 for i in range(k,30));continue
   assert p>0,(q,b,k,p)
   r=B[k][k:];D=lcm(*(x.denominator for x in r));vv=[int(x*D) for x in r];G=gcd(*vv);v=[0]*k+[x//G for x in vv]
   weights.append(F(G,D)**2/p);rows.append(v)
   for i in range(k+1,30):
    if B[i][k]==0:continue
    for j in range(i,30):
     if B[k][j]:B[i][j]-=B[i][k]*B[k][j]/p;B[j][i]=B[i][j]
  W=lcm(*(x.denominator for x in weights)); wi=[int(x*W) for x in weights];K=len(rows);nb=f"{q}B{b}"
  text="import SignedOrbitData\n"+head
  text+=f"""
def blockD{nb}:ℤ := {W}
def blockW{nb}:Array ℤ := {arr(wi)}
def blockG{nb}:Array (Array ℤ) := {nested(list(zip(*rows)))}
def blockMat{nb} (i j:Fin 30):ℤ := orbitIntBlock orbitIdx{name} signFlip5 orbitSign{q} {b} i j
def blockCheck{nb} (i:Fin 30):Prop :=
  intGramRow blockW{nb} blockG{nb} i.val=List.ofFn (fun j:Fin 30=>blockD{nb}*blockMat{nb} i j)
instance blockDec{nb} (i:Fin 30):Decidable (blockCheck{nb} i) :=
  inferInstanceAs (Decidable (intGramRow blockW{nb} blockG{nb} i.val=List.ofFn (fun j:Fin 30=>blockD{nb}*blockMat{nb} i j)))
"""
  for i in range(30):
   text+=f"theorem blockRow{nb}_{i}:blockCheck{nb} {i} := by decide +kernel\n"
  text+=f"""
theorem blockPSD{nb} : Matrix.PosSemidef (fun i j=>(blockMat{nb} i j:ℂ)) := by
  apply intGram_row_certificate (K:={K}) blockMat{nb} blockD{nb} (by decide) blockW{nb} blockG{nb}
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro i
"""
  for i in range(30):
   if i<29:text+=f"  by_cases h{i}:i.val={i}\n  · have he : i={i} := Fin.ext h{i}\n    rw [he]\n    exact blockRow{nb}_{i}\n"
   else:text+=f"  have he : i={i} := Fin.ext (by omega)\n  rw [he]\n  exact blockRow{nb}_{i}\n"
  text+=f"#print axioms blockPSD{nb}\nend Pancake\n"
  (out/f"SignedBlock{nb}.lean").write_text(text)
  print(q,b,K,len(str(W)),flush=True)
data+="end Pancake\n"
(out/'SignedOrbitData.lean').write_text(data)
