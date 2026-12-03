import EntropyAddition
import SingletonTwirl
open Matrix Finset Filter Set
open scoped BigOperators ComplexConjugate ComplexOrder Topology
namespace SpinEntropy
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {k : Type*} [Fintype k] [DecidableEq k]

def QSpec.scale {A : Sq k} (a : QSpec A) (r : ℝ) : QSpec (r•A) where
  val := r • a.val
  U := a.U
  left := a.left
  right := a.right
  eqn := by rw [rd_smul,Matrix.mul_smul,Matrix.smul_mul,← a.eqn]

lemma negMulLog_scale (r x : ℝ) (_hr : 0≤r) (_hx : 0≤x) :
    Real.negMulLog (r*x)=r*Real.negMulLog x+x*Real.negMulLog r := by
  by_cases h:r=0
  · simp [h,Real.negMulLog]
  · by_cases he:x=0
    · simp [he,Real.negMulLog]
    · simp only [Real.negMulLog,Real.log_mul h he]
      ring

lemma entropy_scale {A : Sq k} (a : QSpec A) (ha : ∀j,0≤a.val j) (r : ℝ) (hr : 0≤r) :
    entropyQ (a.scale r)=r*entropyQ a+rt A*Real.negMulLog r := by
  simp only [entropyQ,QSpec.scale,Pi.smul_apply,smul_eq_mul,negMulLog_scale _ _ hr (ha _),
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,a.rt_eq]

lemma trace_exp_cap {A B : Sq k} (a : QSpec A) (b : QSpec B)
    (ha : ∀j,0≤a.val j) (hA : rt A=1) (c : ℝ) (hcap : ∀j,b.val j≤c) :
    rt (A*B)≤c := by
  have hm:=overlap_mass a b
  rw [hA] at hm
  calc
    rt (A*B) = rt (A*b.map id) := congrArg (fun Z => rt (A*Z)) b.map_id.symm
    _ = ∑ j,∑ i,a.val i*Complex.normSq (overlap a b j i)*b.val j := cross_trace a b id
    _ ≤ ∑ j,∑ i,a.val i*Complex.normSq (overlap a b j i)*c := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hcap j) (mul_nonneg (ha i) (Complex.normSq_nonneg _))
    _ = c := by simp_rw [← Finset.sum_mul,hm,one_mul]

def binaryEntropy (x : ℝ) : ℝ := Real.negMulLog x+Real.negMulLog (1-x)

lemma white_mix_psd {A B : Sq k} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (α : ℝ) (hα : 0≤α) (hα1 : α≤1) :
    (α•A+(1-α)•B).PosSemidef := (ha.smul hα).add (hb.smul (sub_nonneg.mpr hα1))

/-- Any white-sector entropy guarantee with maximum eigenvalue 1/2 survives an
arbitrary extra no-erasure density component with the exact aligned entropy bound. -/
theorem white_plus_empty {A B : Sq k} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hA : rt A=1) (hB : rt B=1) (hcap : ∀j,(canonical ha.isHermitian).val j≤1/2)
    (H : ℝ) (hS : Real.log 2+H/2≤S ha.isHermitian)
    (α : ℝ) (hα : 0≤α) (hα1 : α≤1) :
    binaryEntropy (α/2)+(α/2)*H ≤
      S (white_mix_psd ha hb α hα hα1).isHermitian := by
  let hαA := ha.smul hα
  let a := canonical ha.isHermitian
  let b := canonical hb.isHermitian
  let a' := a.scale α
  have hmeans : rt (B*(α•A))≤α/2 := by
    rw [Matrix.mul_smul,rt_smul]
    have hh := trace_exp_cap b a (canonical_nonneg hb) hB (1/2) hcap
    nlinarith [mul_le_mul_of_nonneg_left hh hα]
  have hu : 0≤1-α := sub_nonneg.mpr hα1
  have hd := entropy_add_expectation hαA hb hB (α/2) (by positivity) hmeans (1-α) hu
  have h0 : addEntropy hαA hb 0=S hαA.isHermitian := by
    unfold addEntropy
    apply S_congr _ _ _
    simp [addOp]
  have h1 : addEntropy hαA hb (1-α)=S (white_mix_psd ha hb α hα hα1).isHermitian := by
    unfold addEntropy
    apply S_congr _ _ _
    simp [addOp,max_eq_left hu]
  rw [h0,h1] at hd
  have hscale : S hαA.isHermitian=α*S ha.isHermitian+Real.negMulLog α := by
    change entropyQ (canonical hαA.isHermitian)=α*entropyQ a+Real.negMulLog α
    rw [entropyQ_eq _ a',entropy_scale a (canonical_nonneg ha) α hα,hA,one_mul]
  rw [hscale] at hd
  have hsplit := half_log_split α hα
  have halg : α/2+(1-α)=1-α/2 := by ring
  rw [halg] at hd
  unfold binaryEntropy
  have hmul := mul_le_mul_of_nonneg_left hS hα
  linarith

#print axioms white_plus_empty
end
end SpinEntropy
