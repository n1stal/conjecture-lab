module
public import CrossCostConverse
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FieldSimp
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
namespace PlatypusPPT
namespace General
namespace Cross
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000

variable {A B C D S T:Type}
variable [Fintype A][DecidableEq A][Fintype B][DecidableEq B]
variable [Fintype C][DecidableEq C][Fintype D][DecidableEq D]
variable [Fintype S][Fintype T]

/-- Actual local product Kraus matrix from two input registers
to two output registers. -/
def productKraus (U:Matrix C A ℂ)(V:Matrix D B ℂ):Matrix (C×D) (A×B) ℂ:=
  fun p q=>U p.1 q.1*V p.2 q.2

theorem productKraus_gram (U:Matrix C A ℂ)(V:Matrix D B ℂ):
    (productKraus U V)ᴴ*productKraus U V=productKraus (Uᴴ*U) (Vᴴ*V):=by
  ext ⟨a,b⟩ ⟨a',b'⟩
  simp only[productKraus,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,map_mul,Fintype.sum_prod_type,
    Finset.sum_mul,Finset.mul_sum]
  rw[Finset.sum_comm]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d _
  ring

theorem productKraus_sum_right (U:Matrix C A ℂ)(V:T→Matrix D B ℂ):
    (∑t:T,productKraus U (V t))=productKraus U (∑t:T,V t):=by
  ext p q;simp[productKraus,Finset.mul_sum]
theorem productKraus_sum_left (U:S→Matrix C A ℂ)(V:Matrix D B ℂ):
    (∑s:S,productKraus (U s) V)=productKraus (∑s:S,U s) V:=by
  ext p q;simp[productKraus,Finset.sum_mul]

theorem productKraus_one:
    productKraus (1:Op A) (1:Op B)=1:=by
  ext ⟨a,b⟩ ⟨a',b'⟩
  simp only[productKraus,Matrix.one_apply,Prod.mk.injEq]
  by_cases h:a=a' <;> by_cases h':b=b' <;> simp[h,h']

def conjMatrix (V:Matrix D B ℂ):Matrix D B ℂ:=fun i j=>conj (V i j)
theorem conjMatrix_gram (V:Matrix D B ℂ):
    (conjMatrix V)ᴴ*conjMatrix V=conjMatrix (Vᴴ*V):=by
  ext p q
  simp[conjMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,map_sum,map_mul]

theorem productKraus_ptConj (U:Matrix C A ℂ)(V:Matrix D B ℂ):
    ptConj (adMap (productKraus U V))=adMap (productKraus U (conjMatrix V)):=by
  have he (p q:A×B):
      ptConj (adMap (productKraus U V)) (matrixUnit p q)=
        adMap (productKraus U (conjMatrix V)) (matrixUnit p q):=by
    rcases p with ⟨a,b⟩
    rcases q with ⟨a',b'⟩
    ext ⟨c,d⟩ ⟨c',d'⟩
    rw[ptConj_apply,pt_matrixUnit,pt_apply,adMap_apply,sandwich_unit,adMap_apply,sandwich_unit]
    simp [productKraus,conjMatrix] <;> ring
  ext X
  rw[expand_units X]
  simp_rw[map_sum,map_smul,he]

/-- One-way LOCC implementation in Kraus form. Alice's instrument
outcome is s, which she communicates to Bob. Bob's complete operation
for that outcome has Kraus index t. These are the actual complex
local matrices; both completeness equations are required. -/
structure OneWayScheme (A B C D S T:Type)
    [Fintype A][DecidableEq A][Fintype B][DecidableEq B]
    [Fintype C][DecidableEq C][Fintype D][DecidableEq D]
    [Fintype S][Fintype T] where
  alice:S→Matrix C A ℂ
  bob:S→T→Matrix D B ℂ
  alice_complete:∑s:S,(alice s)ᴴ*alice s=1
  bob_complete:∀s:S,∑t:T,(bob s t)ᴴ*bob s t=1

def OneWayScheme.channel (M:OneWayScheme A B C D S T):QMap (A×B) (C×D):=
  ∑s:S,∑t:T,adMap (productKraus (M.alice s) (M.bob s t))

theorem OneWayScheme.total_gram (M:OneWayScheme A B C D S T):
    ∑s:S,∑t:T,(productKraus (M.alice s) (M.bob s t))ᴴ*
        productKraus (M.alice s) (M.bob s t)=1:=by
  simp_rw[productKraus_gram]
  simp_rw[productKraus_sum_right,M.bob_complete]
  rw[productKraus_sum_left,M.alice_complete,productKraus_one]

theorem OneWayScheme.CP_channel (M:OneWayScheme A B C D S T):CP M.channel:=by
  unfold channel
  apply CP.sum;intro s _
  apply CP.sum;intro t _
  exact adMap_CP _

theorem OneWayScheme.TP_channel (M:OneWayScheme A B C D S T):TP M.channel:=by
  intro X
  unfold channel
  simp only[LinearMap.sum_apply,Matrix.trace_sum,adMap_apply]
  let K (s:S) (t:T):Matrix (C×D) (A×B) ℂ:=productKraus (M.alice s) (M.bob s t)
  change (∑s:S,∑t:T,(K s t*X*(K s t)ᴴ).trace)=X.trace
  calc
    _=∑s:S,∑t:T,((K s t)ᴴ*K s t*X).trace:=by
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro t _
      exact Matrix.trace_mul_cycle _ _ _
    _=((∑s:S,∑t:T,(K s t)ᴴ*K s t)*X).trace:=by
      simp only[Matrix.sum_mul,Matrix.trace_sum]
    _=X.trace:=by
      unfold K
      rw[M.total_gram,Matrix.one_mul]

theorem ptConj_sum_right {U:Type} (F:Finset U)(L:U→QMap (A×B) (C×D)):
    ptConj (∑u∈F,L u)=∑u∈F,ptConj (L u):=by
  ext X p q
  simp[ptConj_apply,LinearMap.sum_apply,Matrix.sum_apply]

theorem OneWayScheme.PPT_channel (M:OneWayScheme A B C D S T):PPTMap M.channel:=by
  refine ⟨M.CP_channel,M.TP_channel,?_⟩
  unfold channel
  simp_rw[ptConj_sum_right,productKraus_ptConj]
  apply CP.sum;intro s _
  apply CP.sum;intro t _
  exact adMap_CP _

/-- Witnessed one-way LOCC as a property of an actual quantum map.
Arbitrary numbers of classical messages and Bob Kraus outcomes. -/
def OneWay (L:QMap (A×B) (C×D)):Prop:=
  ∃s t:ℕ,∃M:OneWayScheme A B C D (Fin s) (Fin t),L=M.channel

theorem OneWay.PPT {L:QMap (A×B) (C×D)}(h:OneWay L):PPTMap L:=by
  obtain ⟨s,t,M,rfl⟩:=h
  exact M.PPT_channel

theorem OneWayScheme.isOneWay (M:OneWayScheme A B C D S T):OneWay M.channel:=by
  let e:=Fintype.equivFin S
  let f:=Fintype.equivFin T
  let M':OneWayScheme A B C D (Fin (Fintype.card S)) (Fin (Fintype.card T)):=
    { alice:=fun s=>M.alice (e.symm s)
      bob:=fun s t=>M.bob (e.symm s) (f.symm t)
      alice_complete:=by
        rw[←M.alice_complete]
        exact Fintype.sum_equiv e.symm _ _ (fun _=>rfl)
      bob_complete:=fun s=>by
        rw[←M.bob_complete (e.symm s)]
        exact Fintype.sum_equiv f.symm _ _ (fun _=>rfl) }
  refine ⟨_,_,M',?_⟩
  unfold channel
  symm
  apply Fintype.sum_equiv e.symm
  intro s
  exact Fintype.sum_equiv f.symm _ _ (fun _=>rfl)

#print axioms OneWayScheme.PPT_channel
#print axioms OneWayScheme.isOneWay
end
end Cross
end General
end PlatypusPPT
