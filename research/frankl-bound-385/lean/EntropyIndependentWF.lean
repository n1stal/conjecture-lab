import EntropyNativeWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {A B C D U V Ω : Type*}
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype U] [Fintype V] [Fintype Ω]

theorem push_independent (P:Law A) (Q:Law B) (f:A→C) (g:B→D) :
    push (independent P Q) (fun ab=>(f ab.1,g ab.2)) =
      independent (push P f) (push Q g) := by
  classical
  apply Law.ext_mass
  funext z
  obtain ⟨c,d⟩:=z
  simp only [push_mass,pushMass,independent]
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hf:f a=c <;> by_cases hg:g b=d <;> simp [Prod.mk.injEq,hf,hg]

def orJoint (P:Law (U×Bool)) (Q:Law (V×Bool)) : Law ((U×V)×Bool) :=
  push (independent P Q) (fun ab=>((ab.1.1,ab.2.1),ab.1.2 || ab.2.2))

theorem orJoint_left (P:Law (U×Bool)) (Q:Law (V×Bool)) :
    leftMarg (orJoint P Q)=independent (leftMarg P) (leftMarg Q) := by
  rw [leftMarg_eq_push,orJoint,push_comp,leftMarg_eq_push P,leftMarg_eq_push Q,←push_independent]
  rfl

theorem orJoint_false_mass (P:Law (U×Bool)) (Q:Law (V×Bool)) (u:U) (v:V) :
    (orJoint P Q).mass ((u,v),false)=P.mass (u,false)*Q.mass (v,false) := by
  classical
  unfold orJoint
  simp only [push_mass,pushMass,independent,Fintype.sum_prod_type,Fintype.sum_bool]
  simp [Prod.mk.injEq]
  calc
    (∑ x,∑ y,if x=u ∧ y=v then P.mass (x,false)*Q.mass (y,false) else 0)=
      ∑ x,if x=u then P.mass (x,false)*Q.mass (v,false) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx:x=u <;> simp [hx]
    _ = _ := by simp

theorem orJoint_native (P:Law (U×Bool)) (Q:Law (V×Bool)) (u:U) (v:V) :
    condMass (orJoint P Q) (u,v) false=condMass P u false*condMass Q v false := by
  unfold condMass
  rw [orJoint_false_mass,orJoint_left]
  change (P.mass (u,false)*Q.mass (v,false))/((leftMarg P).mass u*(leftMarg Q).mass v)=_
  rw [mul_div_mul_comm]

theorem CE_orJoint (P:Law (U×Bool)) (Q:Law (V×Bool)) :
    CE (orJoint P Q)= ∑ u,∑ v,(leftMarg P).mass u*(leftMarg Q).mass v*
      Real.binEntropy (condMass P u false*condMass Q v false) := by
  rw [CE_bool,orJoint_left,Fintype.sum_prod_type]
  simp only [independent,orJoint_native]

def unionBits {n:ℕ} (bits:Ω→Fin n→Bool) (ab:Ω×Ω) (i:Fin n) : Bool :=
  bits ab.1 i || bits ab.2 i

def pairHist {n:ℕ} (bits:Ω→Fin n→Bool) (i:Fin n) (ab:Ω×Ω) :
    (Fin i.val→Bool)×(Fin i.val→Bool) :=
  (history bits i ab.1,history bits i ab.2)

theorem unionHist_from_pair {n:ℕ} (bits:Ω→Fin n→Bool) (i:Fin n) :
    history (unionBits bits) i =
      (fun uv:(Fin i.val→Bool)×(Fin i.val→Bool)=>fun j=>uv.1 j || uv.2 j)∘pairHist bits i := by
  rfl

theorem independent_native_joint {n:ℕ} (P:Law Ω) (bits:Ω→Fin n→Bool) (i:Fin n) :
    joint (independent P P) (bit (unionBits bits) i) (pairHist bits i)=
      orJoint (joint P (bit bits i) (history bits i)) (joint P (bit bits i) (history bits i)) := by
  unfold joint orJoint
  rw [←push_independent,push_comp]
  rfl

def independentBase {n:ℕ} (P:Law Ω) (bits:Ω→Fin n→Bool) (i:Fin n) : ℝ :=
  ∑ u,∑ v,(histLaw P bits i).mass u*(histLaw P bits i).mass v*
    Real.binEntropy (native P bits i u*native P bits i v)

theorem independent_base_condH {n:ℕ} (P:Law Ω) (bits:Ω→Fin n→Bool) (i:Fin n) :
    condH (independent P P) (bit (unionBits bits) i) (pairHist bits i) =
      independentBase P bits i := by
  rw [condH,independent_native_joint,CE_orJoint,joint_left]
  rfl

/-- Actual full-vector OR entropy lower bound from independent native laws. -/
theorem independent_union_entropy {n:ℕ} (P:Law Ω) (bits:Ω→Fin n→Bool) :
    (∑ i:Fin n,independentBase P bits i)≤H (push (independent P P) (unionBits bits)) := by
  rw [H_native_chain]
  apply Finset.sum_le_sum
  intro i _
  rw [←independent_base_condH,unionHist_from_pair bits i]
  exact condH_reduce _ _ _ _

#print axioms independent_union_entropy
end FranklEntropy
