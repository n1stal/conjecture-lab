import ConcaveEntropy
import PairEntropy
open Matrix Finset Filter Set
open scoped BigOperators ComplexConjugate ComplexOrder Topology
namespace SpinEntropy
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma QSpec.map_id {A : Sq n} (a : QSpec A) : a.map id=A := a.eqn.symm

lemma tr_square_bound (A : Sq n) (ha : A.PosSemidef) (h1 : rt A=1) :
    rt (A*A)≤1 := by
  let a := canonical ha.isHermitian
  have hh : rt (A*A)=∑ j,(a.val j)^2 := by
    rw [a.rt_mul,a.conj_diag,rt_rd_mul]
    simp [pow_two]
  rw [hh,← h1,a.rt_eq]
  exact Finset.sum_le_sum fun j _ => by
    have hp := canonical_nonneg ha j
    have hc := trace_cap_eigs a (canonical_nonneg ha) h1 j
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hc)]

/-- Matrix log expectation bound from the scalar tangent inequality. -/
lemma log_expectation_bound {A B : Sq n} (a : QSpec A) (b : QSpec B)
    (ha : ∀i,0≤a.val i) (hA1 : rt A=1) (hb : ∀j,0<b.val j)
    (c : ℝ) (hc : 0<c) (hmean : rt (A*B)≤c) :
    rt (A*b.map Real.log)≤Real.log c := by
  have hmass := overlap_mass a b
  rw [hA1] at hmass
  have hval : (∑ j,∑ i,a.val i*Complex.normSq (overlap a b j i)*b.val j)=rt (A*B) := by
    calc
      _ = rt (A*b.map id) := (cross_trace a b id).symm
      _ = rt (A*B) := congrArg (fun Z => rt (A*Z)) b.map_id
  have hsc (j : n) : Real.log (b.val j)≤Real.log c+b.val j/c-1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (hb j) hc)
    rw [Real.log_div (hb j).ne' hc.ne'] at h
    linarith
  rw [cross_trace]
  calc
    _ ≤ ∑ j,∑ i,a.val i*Complex.normSq (overlap a b j i)*
        (Real.log c+b.val j/c-1) := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hsc j) (mul_nonneg (ha i) (Complex.normSq_nonneg _))
    _ = Real.log c+rt (A*B)/c-1 := by
      simp_rw [mul_sub,mul_add,← mul_div_assoc,mul_one,Finset.sum_sub_distrib,
        Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_div,hmass,hval,one_mul]
    _ ≤ Real.log c := by
      have h := (div_le_one hc).2 hmean
      linarith

def addOp (A B : Sq n) (t : ℝ) : Sq n := A+(max t 0)•B

lemma addOp_psd {A B : Sq n} (ha : A.PosSemidef) (hb : B.PosSemidef) (t : ℝ) :
    (addOp A B t).PosSemidef := ha.add (hb.smul (le_max_right _ _))

def addEntropy {A B : Sq n} (ha : A.PosSemidef) (hb : B.PosSemidef) (t : ℝ) : ℝ :=
  S (addOp_psd ha hb t).isHermitian

/-- A sharp scalar-log finite increment bound using regularized relative entropy.
    No differentiability of matrix entropy or eigenvalue labels is assumed. -/
theorem addEntropy_step {A B : Sq n} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (htB : rt B=1) (c : ℝ) (hc : 0<c) (hmean : rt (B*A)≤c)
    (s t : ℝ) (hs : 0≤s) (hst : s≤t) :
    (t-s)*(-1-Real.log (c+t)) ≤ addEntropy ha hb t-addEntropy ha hb s := by
  have ht : 0≤t := hs.trans hst
  let p := canonical (addOp_psd ha hb s).isHermitian
  let q := canonical (addOp_psd ha hb t).isHermitian
  let b := canonical hb.isHermitian
  have hh (r : ℝ) (hr : 0<r) :
      (t-s)*(-1-Real.log (c+t+r)) ≤ entropyQ (q.shift r)-entropyQ (p.shift r) := by
    let Xp := addOp A B s+r•(1:Sq n)
    let Xq := addOp A B t+r•(1:Sq n)
    have he : Xq=Xp+(t-s)•B := by
      ext i j
      simp [Xp,Xq,addOp,max_eq_left hs,max_eq_left ht,Matrix.add_apply,Matrix.smul_apply,Complex.real_smul]
      ring
    have htr : rt Xp-rt Xq=s-t := by
      simp only [he,rt_add,rt_smul,htB]
      ring
    have hpv (i : n) : 0<(p.shift r).val i :=
      add_pos_of_nonneg_of_pos (canonical_nonneg (addOp_psd ha hb s) i) hr
    have hqv (i : n) : 0<(q.shift r).val i :=
      add_pos_of_nonneg_of_pos (canonical_nonneg (addOp_psd ha hb t) i) hr
    have hrel:=relQ_trace_lower (p.shift r) (q.shift r) hpv hqv
    change rt Xp-rt Xq ≤ _ at hrel
    rw [htr,relQ_trace] at hrel
    have hprod : rt (Xq*(q.shift r).map Real.log) =
        rt (Xp*(q.shift r).map Real.log)+(t-s)*rt (B*(q.shift r).map Real.log) := by
      rw [he,Matrix.add_mul,Matrix.smul_mul,rt_add,rt_smul]
    -- the previous change needs the spectral self-log identity
    have hsl := (q.shift r).self_log
    change rt (Xq*(q.shift r).map Real.log) = _ at hsl
    rw [hsl] at hprod
    have hExp : rt (B*Xq)≤c+t+r := by
      unfold Xq addOp
      rw [max_eq_left ht,Matrix.mul_add,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,mul_one,
        rt_add,rt_add,rt_smul,rt_smul,htB]
      have hb2 := tr_square_bound B hb htB
      linarith [mul_le_mul_of_nonneg_left hb2 ht]
    have hlog := log_expectation_bound b (q.shift r) (canonical_nonneg hb) htB hqv
      (c+t+r) (by linarith) hExp
    have hLog' := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hst)
    change s-t ≤ -entropyQ (p.shift r)-rt (Xp*(q.shift r).map Real.log) at hrel
    linarith
  -- continuity at the singular endpoint, using a globally positive extension of the log
  let g (r : ℝ) := entropyQ (q.shift r)-entropyQ (p.shift r)
    -(t-s)*(-1-Real.log (max (c+t+r) ((c+t)/2)))
  have hPos : 0<c+t := by linarith
  have hgc : Continuous g := by
    refine ((shifted_continuous q).sub (shifted_continuous p)).sub ?_
    refine continuous_const.mul (continuous_const.sub ?_)
    refine ((continuous_const.add continuous_id).max continuous_const).log ?_
    intro r
    exact (lt_of_lt_of_le (by linarith : 0<(c+t)/2) (le_max_right _ _)).ne'
  have hclosed : IsClosed {r | 0≤g r} := isClosed_le continuous_const hgc
  have hsub : Set.Ioi (0:ℝ) ⊆ {r | 0≤g r} := by
    intro r hr
    have hr' : 0<r := hr
    change 0≤g r
    unfold g
    rw [max_eq_left (by linarith : (c+t)/2≤c+t+r)]
    exact sub_nonneg.mpr (hh r hr')
  have hz : (0:ℝ)∈closure (Set.Ioi (0:ℝ)) := by rw [closure_Ioi]; simp
  have hfin:=closure_minimal hsub hclosed hz
  change 0≤g 0 at hfin
  simp only [g,entropy_shift_zero,add_zero,max_eq_left (by linarith : (c+t)/2≤c+t)] at hfin
  change _ ≤ entropyQ q-entropyQ p
  linarith

#print axioms addEntropy_step
end
end SpinEntropy
