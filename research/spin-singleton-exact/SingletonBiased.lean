import PhysicalLift
import WhitePlusEmpty
open Matrix Finset Filter Set
open scoped BigOperators ComplexConjugate ComplexOrder Topology Kronecker
namespace SpinEntropy
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000
variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]

def zeroNoise : Q2 := rd fun b=>if b then 0 else 1

def biasedNoise (q : ℝ) : Q2 := rd fun b=>if b then q else 1-q

lemma zeroNoise_psd : zeroNoise.PosSemidef := by
  apply (diagPSD_iff _).2
  intro b
  cases b <;> norm_num

lemma zeroNoise_trace : zeroNoise.trace=1 := by
  unfold zeroNoise rd
  rw [Matrix.trace_diagonal]
  simp [Fintype.sum_bool]

lemma noise_split (q : ℝ) : biasedNoise q=q•(1:Q2)+(1-2*q)•zeroNoise := by
  ext a b
  cases a <;> cases b <;> simp [biasedNoise,zeroNoise,rd,Matrix.diagonal,
    Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,Complex.real_smul]; ring

def zeroBranches (p : Fin n→ℝ) (τ : RetStates n s) : Sq (Phys n s) :=
  ∑i,p i•liftPort i zeroNoise (τ i)

lemma zeroBranches_psd (p : Fin n→ℝ) (τ : RetStates n s) (hp : ∀i,0≤p i)
    (hτ : ∀i,(τ i).PosSemidef) : (zeroBranches p τ).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _=>(liftPort_psd i zeroNoise (τ i) zeroNoise_psd (hτ i)).smul (hp i)

lemma zeroBranches_trace (p : Fin n→ℝ) (τ : RetStates n s) (hp1 : ∑i,p i=1)
    (hτ : ∀i,rt (τ i)=1) : rt (zeroBranches p τ)=1 := by
  have ht (i : Fin n) : rt (liftPort i zeroNoise (τ i))=rt (τ i) := by
    unfold rt
    rw [liftPort_trace,zeroNoise_trace,one_mul]
  simp only [zeroBranches,rt_sum,rt_smul,ht,hτ,mul_one,hp1]

/-- Actual physical output: a distribution on one noisy physical qubit and the
remaining arbitrary mixed retained programs, plus an optional no-erasure component. -/
def biasedSingletonDensity (p : Fin n→ℝ) (q r : ℝ) (τ : RetStates n s) (σ : Sq (Phys n s)) :
    Sq (Phys n s) :=
  r•(∑ i,p i•liftPort i (biasedNoise q) (τ i))+(1-r)•σ

lemma biased_decomp_raw (p : Fin n→ℝ) (q r : ℝ) (τ : RetStates n s) (σ : Sq (Phys n s)) :
    biasedSingletonDensity p q r τ σ =
      (2*r*q)•singletonDensity p τ+(r*(1-2*q))•zeroBranches p τ+(1-r)•σ := by
  have hW : (∑i,p i•liftPort i 1 (τ i))=(2:ℝ)•singletonDensity p τ := by
    rw [singletonDensity_lift,Finset.smul_sum]
    simp only [smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (2:ℝ)*(p i/2)=p i by ring]
  have hN : (∑i,p i•liftPort i (biasedNoise q) (τ i)) =
      q•(∑i,p i•liftPort i 1 (τ i))+(1-2*q)•zeroBranches p τ := by
    simp only [noise_split,liftPort_addQ,liftPort_smulQ,zeroBranches,Finset.smul_sum,smul_add,
      Finset.sum_add_distrib,smul_smul]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm (p i) q]
    · apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm (p i) (1-2*q)]
  rw [biasedSingletonDensity,hN,hW,smul_add,smul_smul,smul_smul,smul_smul]
  rw [show r*q*2=2*r*q by ring]

lemma biased_decomp (p : Fin n→ℝ) (q r : ℝ) (τ : RetStates n s) (σ : Sq (Phys n s))
    (hp : ∀i,0≤p i) (hp1 : ∑i,p i=1) (_hq : 0≤q) (hq1 : q≤1/2)
    (hr : 0≤r) (hr1 : r≤1) (hτ : ∀i,(τ i).PosSemidef) (ht : ∀i,rt (τ i)=1)
    (hσ : σ.PosSemidef) (hσ1 : rt σ=1) :
    ∃ B : Sq (Phys n s), B.PosSemidef ∧ rt B=1 ∧
      biasedSingletonDensity p q r τ σ = (2*r*q)•singletonDensity p τ+(1-2*r*q)•B := by
  let C := zeroBranches p τ
  let α := 2*r*q
  let a := r*(1-2*q)
  let b := 1-r
  let β := 1-α
  have ha : 0≤a := mul_nonneg hr (by linarith)
  have hb : 0≤b := by unfold b;linarith
  have hab : a+b=β := by unfold a b β α;ring
  have hβ : 0≤β := by linarith
  have hC : C.PosSemidef := zeroBranches_psd p τ hp hτ
  have hC1 : rt C=1 := zeroBranches_trace p τ hp1 ht
  have he : biasedSingletonDensity p q r τ σ=α•singletonDensity p τ+a•C+b•σ :=
    biased_decomp_raw p q r τ σ
  by_cases hh:β=0
  · have ha0 : a=0 := by linarith
    have hb0 : b=0 := by linarith
    refine ⟨σ,hσ,hσ1,?_⟩
    change _=α•singletonDensity p τ+β•σ
    rw [he,ha0,hb0,hh]
    simp
  · let B := (a/β)•C+(b/β)•σ
    have hB : B.PosSemidef := (hC.smul (div_nonneg ha hβ)).add (hσ.smul (div_nonneg hb hβ))
    have hB1 : rt B=1 := by
      simp only [B,rt_add,rt_smul,hC1,hσ1,mul_one]
      rw [← add_div,hab,div_self hh]
    refine ⟨B,hB,hB1,?_⟩
    change _=α•singletonDensity p τ+β•B
    rw [he]
    unfold B
    rw [smul_add,smul_smul,smul_smul]
    rw [show β*(a/β)=a by field_simp,show β*(b/β)=b by field_simp,add_assoc]

lemma biasedSingleton_psd (p : Fin n→ℝ) (q r : ℝ) (τ : RetStates n s) (σ : Sq (Phys n s))
    (hp : ∀i,0≤p i) (hp1 : ∑i,p i=1) (hq : 0≤q) (hq1 : q≤1/2)
    (hr : 0≤r) (hr1 : r≤1) (hτ : ∀i,(τ i).PosSemidef) (ht : ∀i,rt (τ i)=1)
    (hσ : σ.PosSemidef) (hσ1 : rt σ=1) : (biasedSingletonDensity p q r τ σ).PosSemidef := by
  obtain ⟨B,hB,_,he⟩ := biased_decomp p q r τ σ hp hp1 hq hq1 hr hr1 hτ ht hσ hσ1
  have hα : 0≤2*r*q := by positivity
  have hα1 : 2*r*q≤1 := by nlinarith [mul_nonneg hr (show 0≤1-2*q by linarith)]
  rw [he]
  exact white_mix_psd (singletonDensity_psd p τ hp hτ ht) hB (2*r*q) hα hα1

/-- Complete entropy alignment for all subsingleton qubit erasure laws, any common
diagonal qubit noise spectrum (1-q,q), q≤1/2, arbitrary mixed and entangled retained
programs and arbitrary no-erasure state. This is an arbitrary-size original physical
quantum model, not a finite instance. -/
theorem singleton_biased (p : Fin n→ℝ) (q r : ℝ) (τ : RetStates n s) (σ : Sq (Phys n s))
    (hp : ∀i,0≤p i) (hp1 : ∑i,p i=1) (hq : 0≤q) (hq1 : q≤1/2)
    (hr : 0≤r) (hr1 : r≤1) (hτ : ∀i,(τ i).PosSemidef) (ht : ∀i,rt (τ i)=1)
    (hσ : σ.PosSemidef) (hσ1 : rt σ=1) :
    binaryEntropy (r*q)+(r*q)*shannon p ≤
      S (biasedSingleton_psd p q r τ σ hp hp1 hq hq1 hr hr1 hτ ht hσ hσ1).isHermitian := by
  obtain ⟨B,hB,hB1,he⟩ := biased_decomp p q r τ σ hp hp1 hq hq1 hr hr1 hτ ht hσ hσ1
  have hα : 0≤2*r*q := by positivity
  have hα1 : 2*r*q≤1 := by nlinarith [mul_nonneg hr (show 0≤1-2*q by linarith)]
  let hA := singletonDensity_psd p τ hp hτ ht
  have hh := white_plus_empty hA hB (singletonDensity_trace p τ hp1 ht) hB1
    (singletonDensity_cap p τ hp hp1 hτ ht) (shannon p) (singleton_white p τ hp hp1 hτ ht)
    (2*r*q) hα hα1
  rw [show 2*r*q/2=r*q by ring] at hh
  exact hh.trans_eq (S_congr he.symm _ _)

#print axioms singleton_biased
end
end SpinEntropy
