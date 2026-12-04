module
public import UnanimousQuantumPad
public import Mathlib.Analysis.InnerProductSpace.Symmetric

@[expose] public section
noncomputable section
namespace UnanimousNS
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

/-- Literal complex Hilbert-space version of the commuting projective
model. In particular all ordinary finite-dimensional tensor-local
complex PVMs satisfy these actual projection equations. -/
structure ComplexPVM (H:Type*)[NormedAddCommGroup H][InnerProductSpace ℂ H](n k:ℕ) where
  psi:H
  unit:‖psi‖=1
  P:Fin n → Bool → Fin k → H →ₗ[ℂ]H
  sym:∀ i x a u v,⟪P i x a u,v⟫_ℂ=⟪u,P i x a v⟫_ℂ
  idem:∀ i x a v,P i x a (P i x a v)=P i x a v
  ortho:∀ i x a b,a≠b → ∀ v,P i x a (P i x b v)=0
  complete:∀ i x v,∑ a:Fin k,P i x a v=v
  commute:∀ i j,i≠j → ∀ x y a b v,
    P i x a (P j y b v)=P j y b (P i x a v)

variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H]

def complexApply {I:Type*}(A:I → H →ₗ[ℂ]H):List I → H → H
  | [],v => v
  | i::s,v => A i (complexApply A s v)

def complexProb {n k:ℕ}(Q:ComplexPVM H n k)(x:Input n)(z:Word n k):ℝ := 
  ‖complexApply (fun i => Q.P i (x i) (z i)) (parties n) Q.psi‖^2

def complexScore {n k:ℕ}(Q:ComplexPVM H n k):ℝ := 
  ∑ x:Input n,paritySign x*(∑ a:Fin k,complexProb Q x (constant a))

/-- Restriction of scalars preserves every actual joint event
norm. Thus the previously proved real-Hilbert theorem is also a
strict theorem in the literal complex model, without dimension
or reality restriction. -/
theorem complex_quantum_gap {m k:ℕ}(hm:0 < m)(hk:0 < k)
    (Q:ComplexPVM H (2*m+1) k):
    complexScore Q ≤ ceiling m*(1-((ceiling m-1)/(ceiling m+coarseK m))^2)  :=  by
  letI : InnerProductSpace ℝ H  :=  InnerProductSpace.rclikeToReal ℂ H
  letI  :=  IsScalarTower.restrictScalars ℝ ℂ H
  let R:PVMModel H (2*m+1) k := 
    {psi := Q.psi,unit := Q.unit,
     P := fun i x a => (Q.P i x a).restrictScalars ℝ,
     sym := fun i x a u v => by
       change (RCLike.re ⟪Q.P i x a u,v⟫_ℂ:ℝ)=RCLike.re ⟪u,Q.P i x a v⟫_ℂ
       rw [Q.sym],
     idem := Q.idem,ortho := Q.ortho,complete := Q.complete,commute := Q.commute}
  have hlist (A:Fin (2*m+1) → H →ₗ[ℂ]H)(s:List (Fin (2*m+1)))(v:H):
      applyList (fun i => (A i).restrictScalars ℝ) s v=complexApply A s v := by
    induction s with
    | nil => rfl
    | cons i s ih => simp [applyList,complexApply,ih]
  have hp(x:Input (2*m+1))(z:Word (2*m+1) k):R.prob x z=complexProb Q x z := by
    unfold PVMModel.prob PVMModel.event complexProb PVMModel.ops
    change ‖applyList (fun i => (Q.P i (x i) (z i)).restrictScalars ℝ) (parties (2*m+1)) Q.psi‖^2=_
    rw [hlist]
  have hs:score R.behavior=complexScore Q := by
    unfold score diag complexScore
    change (∑ x:Input (2*m+1),paritySign x*(∑ a:Fin k,R.prob x (constant a)))=_
    simp_rw [hp]
  rw [←hs]
  exact actual_quantum_gap R hm hk

theorem complex_quantum_strict_ns {m k:ℕ}(hm:0 < m)(hk:0 < k)
    (Q:ComplexPVM H (2*m+1) k):complexScore Q < ceiling m := 
  (complex_quantum_gap hm hk Q).trans_lt (explicit_ceiling_gap hm)

#print axioms complex_quantum_gap
#print axioms complex_quantum_strict_ns
end UnanimousNS
