from pathlib import Path
from itertools import permutations
p=Path.cwd()
P=list(permutations(range(5)));ix={v:i for i,v in enumerate(P)};assert len(P)==120
head="namespace Pancake\nopen scoped BigOperators Matrix ComplexOrder\nopen Finset\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n"
def arr(a):return "#["+",".join(map(str,a))+"]"
def nested(a):return "#[\n  "+",\n  ".join(arr(x) for x in a)+"]"
for name,pairs in [('A',[(0,1),(2,3)]),('B',[(0,1),(3,4)])]:
 labels=[]
 for g in range(4):
  e=list(range(5))
  for a,(x,y) in enumerate(pairs):
   if g>>a&1:e[x],e[y]=e[y],e[x]
  labels.append(e)
 visited=set(); orb=[]
 for x in P:
  if x in visited:continue
  Ps=[tuple(e[y] for y in x) for e in labels]
  visited.update(Ps);orb.append(Ps)
 back={x:(i,g) for i,row in enumerate(orb) for g,x in enumerate(row)}
 Q=[[back[row[0][:k][::-1]+row[0][k:]] for k in range(1,6)] for row in orb]
 Qstr=nested([[f"({i},{g})" for i,g in row]for row in Q])
 s=f"import SignedOrbitSparse\nimport SignedOrbitGroup{name}\n"+head+f"""
def quotNext{name}Data:Array (Array (ℕ×ℕ)) := {Qstr}
def quotNext{name} (i:Fin 30)(k:Fin 5):Fin 30×Fin 4 :=
  let p := (quotNext{name}Data[i.val]!).getD k.val (0,0)
  (Fin.ofNat 30 p.1,Fin.ofNat 4 p.2)
theorem quotNext{name}_correct : ∀i k,quotNext{name} i k=orbitBack{name} (signFlip5 (orbitIdx{name} (i,0)) k) := by decide +kernel
theorem orbitBack{name}_right : ∀p:Fin 120,orbitIdx{name} (orbitBack{name} p)=p := by decide +kernel
end Pancake
"""
 (p/f'SignedOrbitQuot{name}.lean').write_text(s)
 for q in ([2,4,5] if name=='A' else [3]):
  V=[[(-1)**sum(x<q for x in row[0][:k]) for k in range(1,6)] for row in orb]
  s=f"import SignedOrbitQuot{name}\nimport SignedOrbitSign{q}\n"+head+f"""
def quotVal{q}Data:Array (Array ℤ) := {nested(V)}
def quotVal{q}(i:Fin 30)(k:Fin 5):ℤ := (quotVal{q}Data[i.val]!).getD k.val 0
theorem quotVal{q}_correct : ∀i k,quotVal{q} i k=orbitSign{q} (orbitIdx{name} (i,0)) k := by decide +kernel
theorem blockQuot{q}_actual (b:Fin 4)(i j:Fin 30):
    orbitIntBlock orbitIdx{name} signFlip5 orbitSign{q} b i j=quotientBlock quotNext{name} quotVal{q} b i j :=
  orbitBlock_eq_quotient orbitIdx{name} orbitBack{name} signFlip5 orbitSign{q}
    orbitIdx{name}_bijective.injective orbitBack{name}_right quotNext{name} quotVal{q} quotNext{name}_correct quotVal{q}_correct b i j
end Pancake
"""
  (p/f'SignedOrbitVal{q}.lean').write_text(s)
  for b in range(4):
   nb=f"{q}B{b}"
   s=(p/f'SignedBlock{nb}.lean').read_text()
   s=s.replace("import SignedOrbitData",f"import SignedOrbitVal{q}")
   s=s.replace(f"orbitIntBlock orbitIdx{name} signFlip5 orbitSign{q} {b} i j",f"quotientBlock quotNext{name} quotVal{q} {b} i j")
   s=s.replace(f"theorem blockPSD{nb} :",f"theorem blockCert{nb} :")
   s=s.replace(f"#print axioms blockPSD{nb}",f"""
theorem blockPSD{nb} : Matrix.PosSemidef (fun i j=>(orbitIntBlock orbitIdx{name} signFlip5 orbitSign{q} {b} i j:ℂ)) := by
  simpa only [blockQuot{q}_actual,blockMat{nb}] using blockCert{nb}
#print axioms blockPSD{nb}""")
   (p/f'SignedQBlock{nb}.lean').write_text(s)
