import SingletonMixed
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
open Matrix Finset Filter Set
open scoped BigOperators ComplexConjugate ComplexOrder Topology Kronecker
namespace SpinEntropy
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {k : Type*} [Fintype k] [DecidableEq k]

lemma QSpec.capPSD {A : Sq k} (a : QSpec A) (c : ℝ) :
    (c•(1:Sq k)-A).PosSemidef ↔ ∀j,a.val j≤c := by
  have hconj : a.Uᴴ*(c•(1:Sq k)-A)*a.U=rd (fun j=>c-a.val j) := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,a.left,a.conj_diag]
    ext i j
    by_cases h:i=j <;> simp [rd,Matrix.diagonal,h,Matrix.one_apply,Complex.real_smul]
  constructor
  · intro h
    have hh := h.conjTranspose_mul_mul_same a.U
    rw [hconj,diagPSD_iff] at hh
    exact fun j=>sub_nonneg.mp (hh j)
  · intro h
    have hh : (rd (fun j=>c-a.val j)).PosSemidef := (diagPSD_iff _).2 (fun j=>sub_nonneg.mpr (h j))
    rw [← hconj] at hh
    have he := hh.mul_mul_conjTranspose_same a.U
    rwa [a.conj_back] at he

lemma density_complement_psd (A : Sq k) (hA : A.PosSemidef) (hm : rt A=1) :
    ((1:Sq k)-A).PosSemidef := by
  let a := canonical hA.isHermitian
  simpa only [one_smul] using (a.capPSD 1).2 (trace_cap_eigs a (canonical_nonneg hA) hm)

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]
abbrev Phys (n : ℕ) (s : Type*) := Bits n×s

def liftPort (i : Fin n) (Q : Q2) (τ : Sq (RestBits i×s)) : Sq (Phys n s) :=
  fun x y=>Q (x.1 i) (y.1 i)*τ (cutBits i x.1,x.2) (cutBits i y.1,y.2)

lemma liftPort_psd (i : Fin n) (Q : Q2) (τ : Sq (RestBits i×s))
    (hQ : Q.PosSemidef) (hτ : τ.PosSemidef) : (liftPort i Q τ).PosSemidef := by
  let e : Phys n s→Bool×(RestBits i×s) := fun x=>(x.1 i,(cutBits i x.1,x.2))
  exact (hQ.kronecker hτ).submatrix e

lemma liftPort_trace (i : Fin n) (Q : Q2) (τ : Sq (RestBits i×s)) :
    (liftPort i Q τ).trace=Q.trace*τ.trace := by
  change (∑ x : Phys n s,Q (x.1 i) (x.1 i)*τ (cutBits i x.1,x.2) (cutBits i x.1,x.2)) =
    (∑ b:Bool,Q b b)*(∑ y : RestBits i×s,τ y y)
  rw [Fintype.sum_prod_type,sum_splitBits i]
  simp only [joinBits_self,cut_joinBits]
  simp only [Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  exact Finset.sum_comm

lemma liftPort_true_one (i : Fin n) :
    liftPort (s:=s) i 1 1=1 := by
  ext x y
  by_cases he : x=y
  · subst y; simp [liftPort,Matrix.one_apply]
  · have hh : ¬(x.1 i=y.1 i ∧ (cutBits i x.1,x.2)=(cutBits i y.1,y.2)) := by
      intro hz
      apply he
      have h1 : cutBits i x.1=cutBits i y.1 := congrArg Prod.fst hz.2
      have h2 : x.2=y.2 := congrArg (fun z : RestBits i×s=>z.2) hz.2
      have h3 : x.1=y.1 := (splitBits i).injective (Prod.ext hz.1 h1)
      exact Prod.ext h3 h2
    simp only [liftPort,Matrix.one_apply,he,ite_false]
    by_cases hbit : x.1 i=y.1 i
    · have hrest : (cutBits i x.1,x.2)≠(cutBits i y.1,y.2) := fun hh' => hh ⟨hbit,hh'⟩
      simp [hbit,hrest]
    · simp [hbit]

lemma liftPort_sub (i : Fin n) (Q : Q2) (A B : Sq (RestBits i×s)) :
    liftPort i Q (A-B)=liftPort i Q A-liftPort i Q B := by
  ext x y
  simp [liftPort,Matrix.sub_apply,mul_sub]

lemma liftPort_addQ (i : Fin n) (Q R : Q2) (A : Sq (RestBits i×s)) :
    liftPort i (Q+R) A=liftPort i Q A+liftPort i R A := by
  ext x y
  simp [liftPort,Matrix.add_apply,add_mul]

lemma liftPort_smulQ (i : Fin n) (Q : Q2) (A : Sq (RestBits i×s)) (r : ℝ) :
    liftPort i (r•Q) A=r•liftPort i Q A := by
  ext x y
  simp [liftPort,Matrix.smul_apply,smul_mul_assoc,mul_assoc]

lemma singletonDensity_lift (p : Fin n→ℝ) (τ : RetStates n s) :
    singletonDensity p τ = ∑ i,(p i/2)•liftPort i 1 (τ i) := by
  ext x y
  simp only [singletonDensity,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,liftPort,Matrix.one_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he:x.1 i=y.1 i <;> simp [he]

lemma liftPort_rt_one (i : Fin n) (τ : Sq (RestBits i×s)) :
    rt (liftPort i 1 τ)=2*rt τ := by
  unfold rt
  rw [liftPort_trace,Matrix.trace_one]
  simp [Complex.mul_re,Fintype.card_bool]

lemma singletonDensity_trace (p : Fin n→ℝ) (τ : RetStates n s) (hp1 : ∑ i,p i=1)
    (ht : ∀i,rt (τ i)=1) : rt (singletonDensity p τ)=1 := by
  rw [singletonDensity_lift,rt_sum]
  simp only [rt_smul,liftPort_rt_one,ht,mul_one,div_mul_eq_mul_div]
  convert hp1 using 1
  congr 1; ext i
  ring

lemma singletonDensity_cap (p : Fin n→ℝ) (τ : RetStates n s) (hp : ∀i,0≤p i)
    (hp1 : ∑ i,p i=1) (hτ : ∀i,(τ i).PosSemidef) (ht : ∀i,rt (τ i)=1) :
    ∀j,(canonical (singletonDensity_psd p τ hp hτ ht).isHermitian).val j≤1/2 := by
  let a := canonical (singletonDensity_psd p τ hp hτ ht).isHermitian
  apply (a.capPSD (1/2)).1
  have he : (1/2:ℝ)•(1:Sq (Phys n s))-singletonDensity p τ =
      ∑ i,(p i/2)•liftPort i 1 ((1:Sq (RestBits i×s))-τ i) := by
    simp_rw [liftPort_sub,liftPort_true_one,smul_sub,Finset.sum_sub_distrib,← singletonDensity_lift]
    rw [← Finset.sum_smul,← Finset.sum_div,hp1]
  rw [he]
  exact Matrix.posSemidef_sum _ fun i _=>
    (liftPort_psd i 1 _ Matrix.PosSemidef.one (density_complement_psd (τ i) (hτ i) (ht i))).smul
      (div_nonneg (hp i) (by norm_num))

#print axioms singletonDensity_cap
#print axioms singletonDensity_trace
end
end SpinEntropy
