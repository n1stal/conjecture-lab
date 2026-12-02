from pathlib import Path
from itertools import permutations
from math import factorial
import re
out=Path.cwd()
def arr(xs):return '#['+','.join(map(str,xs))+']'
def nested(xs):return '#[\n  '+',\n  '.join(arr(x) for x in xs)+']'
head="""namespace Pancake
open scoped BigOperators Matrix ComplexOrder
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
"""
flip="import SignedFiniteFast\nimport SignedTables\n"+head
for n in range(4,6):
 P=list(permutations(range(n)));ix={p:i for i,p in enumerate(P)};N=len(P)
 fl=[[ix[p[:k][::-1]+p[k:]] for k in range(1,n+1)] for p in P]
 flip+=f"""
def signFlip{n}Data : Array (Array ℕ) := {nested(fl)}
def signFlip{n} (i:Fin {N}) (k:Fin {n}) : Fin {N} :=
  Fin.ofNat {N} ((signFlip{n}Data[i.val]!).getD k.val 0)
theorem signFlip{n}_correct : ∀(i:Fin {N})(k l:Fin {n}),signedTable{n} (signFlip{n} i k) l=reverseAt k (signedTable{n} i l) := by decide +kernel
"""
 for q in range(2,n+1):
  A=[[(-1)**sum(x<q for x in p[:k]) for k in range(1,n+1)] for p in P]
  text="import SignedFlip\nimport SignedData"+str(n)+"Q"+str(q)+"\n"+head
  name=f"{n}Q{q}"
  data=(out/f"SignedData{name}.lean").read_text()
  K=int(re.search(r'def signedW'+name+r' \(k:Fin (\d+)\)',data).group(1))
  text+=f"""
def signValue{name}Data : Array (Array ℤ) := {nested(A)}
def signValue{name} (i:Fin {N}) (k:Fin {n}) : ℤ := (signValue{name}Data[i.val]!).getD k.val 0
theorem signValue{name}_correct : ∀(i:Fin {N})(k:Fin {n}),signValue{name} i k=if (∑ l:Fin {n},if (signedTable{n} i l).val≤k.val then canonCharge {q} l else 0)=0 then 1 else -1 := by decide +kernel
theorem certWsize{name} : signedW{name}Data.size={K} := by decide +kernel
theorem certGsize{name} : signedG{name}Data.size={N} := by decide +kernel
theorem certGcolsize{name} : ∀i:Fin {N},(signedG{name}Data[i.val]!).size={K} := by decide +kernel
def fastCheck{name} (i:Fin {N}) : Prop :=
  intGramRow signedW{name}Data signedG{name}Data i.val =
    List.ofFn (fun j:Fin {N}=>signedD{name}*neighborMat signFlip{n} signValue{name} i j)
instance fastCheckDec{name} (i:Fin {N}) : Decidable (fastCheck{name} i) :=
  inferInstanceAs (Decidable (intGramRow signedW{name}Data signedG{name}Data i.val =
    List.ofFn (fun j:Fin {N}=>signedD{name}*neighborMat signFlip{n} signValue{name} i j)))
"""
  # Check individual row, no universal loops. Use explicit Fin constant, then convert i=by omega in combined.
  for i in range(N):
   text+=f"theorem fastRow{name}_{i} : fastCheck{name} {i} := by decide +kernel\n"
  text+=f"theorem signedFastPSD{name} : (sectorMatrix (canonCharge (n:={n}) {q})-1).PosSemidef := by\n"
  text+=f"""  apply rowCheck_certificate signedTable{n} signedTable{n}_bijective signedTable{n}_injective (by decide) {q}
    signFlip{n} signValue{name} signFlip{n}_correct signValue{name}_correct
    signedD{name} signedD{name}_pos signedW{name}Data signedG{name}Data
    certWsize{name} certGsize{name} certGcolsize{name} signedW{name}_nonneg
  intro i
"""
  for i in range(N):
   if i<N-1:
    text+=f"  by_cases h{i}:i.val={i}\n  · have he : i={i} := Fin.ext h{i}\n    rw [he]\n    exact fastRow{name}_{i}\n"
   else:text+=f"  have he : i={i} := Fin.ext (by omega)\n  rw [he]\n  exact fastRow{name}_{i}\n"
  text+=f"#print axioms signedFastPSD{name}\nend Pancake\n"
  (out/f"SignedFast{name}.lean").write_text(text)
flip+="end Pancake\n"
(out/"SignedFlip.lean").write_text(flip)
