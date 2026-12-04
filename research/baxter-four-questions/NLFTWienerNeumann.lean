module
public import NLFTWienerL2
public import NLFTWordBound
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators Topology
open UniformSpace Filter
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- The actual completed right-tail K operator, with convolution
multipliers and genuine coefficient projections. -/
def wK (b:Wiener)(n:ℤ):Wiener→L[ℂ]Wiener :=
  (wproject (fun j=>0≤j)).comp
    ((ContinuousLinearMap.mul ℂ Wiener (wreflect b)).comp
      ((wproject (fun j=>n<j)).comp (ContinuousLinearMap.mul ℂ Wiener b)))

@[simp] theorem wK_apply (b:Wiener)(n:ℤ)(u:Wiener):
    wK b n u=wproject (fun j=>0≤j) (wreflect b*wproject (fun j=>n<j) (b*u)) := rfl

theorem wK_norm_bound (b:Wiener)(n:ℤ)(u:Wiener):‖wK b n u‖≤‖b‖^2*‖u‖ := by
  rw [wK_apply]
  calc
    _ ≤ ‖wreflect b*wproject (fun j=>n<j) (b*u)‖:=wproject_norm_le _ _
    _ ≤ ‖wreflect b‖*‖wproject (fun j=>n<j) (b*u)‖:=norm_mul_le _ _
    _ ≤ ‖b‖*‖b*u‖:=by
      rw [wnorm_reflect]
      exact mul_le_mul_of_nonneg_left (wproject_norm_le _ _) (norm_nonneg _)
    _ ≤ ‖b‖*(‖b‖*‖u‖):=mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
    _ = _:=by ring

theorem wK_norm2_bound (b:Wiener)(n:ℤ)(u:Wiener):norm2W (wK b n u)≤‖b‖^2*norm2W u := by
  rw [wK_apply]
  calc
    _ ≤ norm2W (wreflect b*wproject (fun j=>n<j) (b*u)):=norm2W_project _ _
    _ ≤ ‖wreflect b‖*norm2W (wproject (fun j=>n<j) (b*u)):=norm2W_mul_le _ _
    _ ≤ ‖b‖*norm2W (b*u):=by
      rw [wnorm_reflect]
      exact mul_le_mul_of_nonneg_left (norm2W_project _ _) (norm_nonneg _)
    _ ≤ ‖b‖*(‖b‖*norm2W u):=mul_le_mul_of_nonneg_left (norm2W_mul_le _ _) (norm_nonneg _)
    _ = _:=by ring

theorem wK_opnorm (b:Wiener)(n:ℤ):‖wK b n‖≤‖b‖^2 :=
  (wK b n).opNorm_le_bound (sq_nonneg _) (wK_norm_bound b n)

@[simp] theorem wK_emb (b u:Laurent)(n:ℤ):wK (wEmb b) n (wEmb u)=wEmb (finiteK b n u) := by
  rw [wK_apply,wreflect_emb,←map_mul wEmb,wproject_emb,←map_mul wEmb,wproject_emb]
  rfl

def wIter (b:Wiener)(n:ℤ):ℕ→Wiener
  | 0=>1
  | r+1=>wK b n (wIter b n r)

@[simp] theorem wIter_emb (b:Laurent)(n:ℤ)(r:ℕ):
    wIter (wEmb b) n r=wEmb (finiteIter b n r) := by
  induction r with
  | zero=>simp [wIter,finiteIter]
  | succ r ih=>simp only [wIter,finiteIter,ih,wK_emb]

/-- Continuity with respect to the actual datum b, needed to pass the
finite word estimate to its Banach completion. -/
@[fun_prop] lemma wIter_cont (n:ℤ)(r:ℕ):Continuous (fun b:Wiener=>wIter b n r) := by
  induction r with
  | zero=>exact continuous_const
  | succ r ih=>
    simp only [wIter,wK_apply]
    exact (wproject_cont _).comp (wreflect_cont.mul ((wproject_cont _).comp (continuous_id.mul ih)))

lemma wIter_norm (b:Wiener)(n:ℤ)(r:ℕ):‖wIter b n r‖≤(‖b‖^2)^r := by
  induction r with
  | zero=>simp [wIter]
  | succ r ih=>
    rw [wIter,pow_succ']
    exact (wK_norm_bound b n _).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _))

lemma wIter_support (b:Wiener)(n:ℤ)(r:ℕ):WSupport (wIter b n r) (fun j=>0≤j) := by
  cases r with
  | zero=>simpa [wIter] using wSupport_one (fun j=>0≤j) (by decide)
  | succ r=>rw [wIter,wK_apply];exact wSupport_project _ _

/-- The exact common finite coefficient envelope survives completion.
No count of Fourier words or weakening of its unit threshold. -/
theorem wIter_word_bound (b:Wiener)(S:Finset ℤ)(r:ℕ):
    (∑ n ∈ S,‖wcoef (b*wIter b n r) n‖)≤‖b‖^(2*r+1) := by
  refine UniformSpace.Completion.induction_on b ?_ ?_
  · exact isClosed_le (continuous_finsetSum S fun n _=>
      continuous_norm.comp ((wcoef_cont n).comp (continuous_id.mul (wIter_cont n r))))
      (continuous_norm.pow _)
  · intro p
    rw [←wEmb_coe p,norm_wEmb]
    simp_rw [wIter_emb,←map_mul wEmb,wcoef_emb]
    exact finite_neumann_word_bound p S r

lemma wnorm_sq_lt_one {b:Wiener}(hb:‖b‖<1):‖b‖^2<1 := by
  nlinarith [norm_nonneg b]

lemma wIter_summable_norm (b:Wiener)(n:ℤ)(hb:‖b‖<1):
    Summable (fun r:ℕ=>‖wIter b n r‖) := by
  exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (wIter_norm b n)
    (summable_geometric_of_lt_one (sq_nonneg _) (wnorm_sq_lt_one hb))

lemma wIter_summable (b:Wiener)(n:ℤ)(hb:‖b‖<1):Summable (wIter b n) :=
  (wIter_summable_norm b n hb).of_norm

/-- The convergent genuine Wiener Neumann resolvent. -/
def wNeumann (b:Wiener)(n:ℤ):Wiener := ∑' r:ℕ,wIter b n r

theorem wNeumann_equation (b:Wiener)(n:ℤ)(hb:‖b‖<1):
    wNeumann b n=1+wK b n (wNeumann b n) := by
  unfold wNeumann
  rw [(wK b n).map_tsum (wIter_summable b n hb)]
  exact (wIter_summable b n hb).tsum_eq_zero_add

theorem wNeumann_smul_equation (b:Wiener)(n:ℤ)(hb:‖b‖<1)(c:ℂ):
    c • wNeumann b n=wscalar c+wK b n (c • wNeumann b n) := by
  calc
    _ = c • (1+wK b n (wNeumann b n)):=congrArg (fun x:Wiener=>c • x) (wNeumann_equation b n hb)
    _ = _ := by rw [smul_add,←map_smul,wscalar_smul,mul_one]

theorem wNeumann_support (b:Wiener)(n:ℤ)(hb:‖b‖<1):
    WSupport (wNeumann b n) (fun j=>0≤j) :=
  wSupport_tsum _ (wIter_summable b n hb) (wIter_support b n)

theorem wNeumann_norm (b:Wiener)(n:ℤ)(hb:‖b‖<1):
    ‖wNeumann b n‖≤(1-‖b‖^2)⁻¹ := by
  unfold wNeumann
  exact tsum_of_norm_bounded (hasSum_geometric_of_lt_one (sq_nonneg _) (wnorm_sq_lt_one hb))
    (wIter_norm b n)

lemma wIter_coeff_summable_norm (b:Wiener)(n:ℤ)(hb:‖b‖<1):
    Summable (fun r:ℕ=>‖wcoef (b*wIter b n r) n‖) := by
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
  · intro r
    calc
      _ ≤ ‖b*wIter b n r‖:=norm_wcoef_le _ _
      _ ≤ ‖b‖*‖wIter b n r‖:=norm_mul_le _ _
      _ ≤ ‖b‖*(‖b‖^2)^r:=mul_le_mul_of_nonneg_left (wIter_norm b n r) (norm_nonneg _)
  · exact (summable_geometric_of_lt_one (sq_nonneg _) (wnorm_sq_lt_one hb)).mul_left _

lemma wNeumann_coef_tsum (b:Wiener)(n:ℤ)(hb:‖b‖<1):
    wcoef (b*wNeumann b n) n=∑' r:ℕ,wcoef (b*wIter b n r) n := by
  unfold wNeumann
  rw [←(wIter_summable b n hb).tsum_mul_left b,
    wcoef_tsum _ ((wIter_summable b n hb).mul_left b)]

/-- The unit-radius coefficient sum, uniform in all cuts. -/
theorem wNeumann_sum_bound (b:Wiener)(S:Finset ℤ)(hb:‖b‖<1):
    (∑ n ∈ S,‖wcoef (b*wNeumann b n) n‖)≤‖b‖/(1-‖b‖^2) := by
  let f:ℤ→ℕ→ℝ:=fun n r=>‖wcoef (b*wIter b n r) n‖
  have hs:∀ n:ℤ,Summable (f n):=fun n=>wIter_coeff_summable_norm b n hb
  have hbound:∀ r:ℕ,∑ n ∈ S,f n r≤‖b‖*(‖b‖^2)^r := by
    intro r
    have h:=wIter_word_bound b S r
    rw [pow_succ,pow_mul,mul_comm] at h
    exact h
  have hg:Summable (fun r:ℕ=>‖b‖*(‖b‖^2)^r) :=
    (summable_geometric_of_lt_one (sq_nonneg _) (wnorm_sq_lt_one hb)).mul_left _
  have ht:Summable (fun r:ℕ=>∑ n ∈ S,f n r) :=
    Summable.of_nonneg_of_le (fun r=>Finset.sum_nonneg fun n _=>norm_nonneg _) hbound hg
  calc
    _ ≤ ∑ n ∈ S,∑' r:ℕ,f n r := by
      apply Finset.sum_le_sum
      intro n hn
      rw [wNeumann_coef_tsum b n hb]
      exact norm_tsum_le_tsum_norm (hs n)
    _ = ∑' r:ℕ,∑ n ∈ S,f n r := (Summable.tsum_finsetSum (fun n _=>hs n)).symm
    _ ≤ ∑' r:ℕ,‖b‖*(‖b‖^2)^r := ht.tsum_le_tsum hbound hg
    _ = _ := by
      rw [tsum_mul_left,tsum_geometric_of_lt_one (sq_nonneg _) (wnorm_sq_lt_one hb),div_eq_mul_inv]

theorem wNeumann_tsum_bound (b:Wiener)(hb:‖b‖<1):
    Summable (fun n:ℤ=>‖wcoef (b*wNeumann b n) n‖) ∧
    (∑' n:ℤ,‖wcoef (b*wNeumann b n) n‖)≤‖b‖/(1-‖b‖^2) := by
  exact ⟨summable_of_sum_le (fun _=>norm_nonneg _) (fun S=>wNeumann_sum_bound b S hb),
    Real.tsum_le_of_sum_le (fun _=>norm_nonneg _) (fun S=>wNeumann_sum_bound b S hb)⟩

/-- A quantitative l2 stability inequality for any approximate
right-tail equation in the genuine Wiener algebra. -/
theorem norm2W_resolvent_diff (b:Wiener)(n:ℤ)(hb:‖b‖<1)(c:ℂ)(u:Wiener):
    norm2W (u-c • wNeumann b n)≤
      norm2W (u-wscalar c-wK b n u)/(1-‖b‖^2) := by
  let v:=c • wNeumann b n
  have hv:v=wscalar c+wK b n v:=wNeumann_smul_equation b n hb c
  have hz:v-wscalar c-wK b n v=0 := by
    apply sub_eq_zero.mpr
    exact (sub_eq_iff_eq_add).mpr (hv.trans (add_comm _ _))
  have he:(u-wscalar c-wK b n u)+wK b n (u-v)=u-v := by
    rw [map_sub]
    calc
      _ = (u-v)+(v-wscalar c-wK b n v):=by abel
      _ = _:=by rw [hz,add_zero]
  have h:=norm2W_add (u-wscalar c-wK b n u) (wK b n (u-v))
  rw [he] at h
  have hK:=wK_norm2_bound b n (u-v)
  have hd:0<1-‖b‖^2:=sub_pos.mpr (wnorm_sq_lt_one hb)
  change norm2W (u-v)≤_
  apply (le_div_iff₀ hd).mpr
  nlinarith

#print axioms wK_norm2_bound
#print axioms wIter_word_bound
#print axioms wNeumann_equation
#print axioms wNeumann_sum_bound
#print axioms norm2W_resolvent_diff
end BaxterNLFT
end
