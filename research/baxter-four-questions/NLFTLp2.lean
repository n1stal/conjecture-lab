module
public import NLFTDFT
public import NLFTNativeSequence
public import NLFTHalfProject
public import Mathlib.Analysis.Normed.Lp.lpSpace

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators ENNReal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- The actual square-summable bilateral Fourier sequence space. -/
abbrev FourierL2 := lp (fun _ : ℤ=>ℂ) (2:ℝ≥0∞)

instance l2Fact : Fact (1≤(2:ℝ≥0∞)):=⟨by norm_num⟩

lemma l2_norm_sq (x:FourierL2):
    ‖x‖^2=∑' k:ℤ,‖x k‖^2 := by
  calc
    _ = ‖x‖^(2:ℝ≥0∞).toReal:=by norm_cast
    _ = ∑' k:ℤ,‖x k‖^(2:ℝ≥0∞).toReal:=lp.norm_rpow_eq_tsum (by norm_num) x
    _ = _:=by norm_cast

lemma l2_summable (x:FourierL2):Summable (fun k:ℤ=>‖x k‖^2) := by
  have h:Summable (fun k:ℤ=>‖x k‖^(2:ℝ≥0∞).toReal):=(lp.memℓp x).summable (by norm_num)
  convert h using 1
  ext k
  norm_cast

def l2Emb (p:Laurent):FourierL2 :=
  ⟨fun k=>coef p k,by
    apply memℓp_gen
    have h:=finite_l2_actual p
    convert h using 1
    ext k
    norm_cast⟩

@[simp] lemma l2Emb_apply (p:Laurent)(k:ℤ):l2Emb p k=coef p k:=rfl
@[simp] lemma l2Emb_zero:l2Emb 0=0:=by apply lp.ext;funext k;rfl
@[simp] lemma l2Emb_add (p q:Laurent):l2Emb (p+q)=l2Emb p+l2Emb q:=by
  apply lp.ext;funext k;rfl
@[simp] lemma l2Emb_neg (p:Laurent):l2Emb (-p)= -l2Emb p:=by
  apply lp.ext;funext k;rfl
@[simp] lemma l2Emb_sub (p q:Laurent):l2Emb (p-q)=l2Emb p-l2Emb q:=by
  apply lp.ext;funext k;rfl

def l2EmbAdd : Laurent→+FourierL2 where
  toFun:=l2Emb
  map_zero':=l2Emb_zero
  map_add':=l2Emb_add

lemma l2Emb_sum {ι:Type*}(S:Finset ι)(f:ι→Laurent):
    l2Emb (∑ i ∈ S,f i)=∑ i ∈ S,l2Emb (f i):=map_sum l2EmbAdd _ _

lemma l2Emb_mono (k:ℤ)(c:ℂ):l2Emb (mono k c)=lp.single (2:ℝ≥0∞) k c := by
  apply lp.ext
  funext j
  change coef (mono k c) j=lp.single (E:=fun _:ℤ=>ℂ) (2:ℝ≥0∞) k c j
  by_cases h:k=j
  · subst j;rw [coef_mono,ite_eq_left rfl,lp.single_apply_self]
  · rw [coef_mono,ite_eq_right h,lp.single_apply_ne _ _ _ (Ne.symm h)]

lemma l2Emb_norm_sq (p:Laurent):‖l2Emb p‖^2=l2Sq p := by
  rw [l2_norm_sq]
  change (∑' k:ℤ,‖coef p k‖^2)=_
  rw [tsum_eq_sum (s:=supp p) (fun k hk=>by rw [coef_eq_zero_of_notMem hk,norm_zero];norm_num)]
  rfl

lemma l2Emb_norm_le_Wnorm (p:Laurent):‖l2Emb p‖≤Wnorm p := by
  calc
    _ = ‖l2Emb (∑ k ∈ supp p,mono k (coef p k))‖:=congrArg (fun x=>‖l2Emb x‖) (mono_sum p).symm
    _ ≤ ∑ k ∈ supp p,‖l2Emb (mono k (coef p k))‖:=by rw [l2Emb_sum];exact norm_sum_le _ _
    _ = _:=by simp [l2Emb_mono,lp.norm_single (by norm_num : (0:ℝ≥0∞)<2),Wnorm]

lemma l2_coordinate_le (x:FourierL2)(k:ℤ):‖x k‖≤‖x‖ :=
  lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞)≠0) x k

lemma l2_sum_sq_le (x:FourierL2)(S:Finset ℤ):
    (∑ k ∈ S,‖x k‖^2)≤‖x‖^2 := by
  rw [l2_norm_sq]
  exact (l2_summable x).sum_le_tsum S (fun _ _=>by positivity)

lemma complex_mul_star_normsq (z:ℂ):z*star z=((‖z‖^2:ℝ):ℂ) := by
  change z*(starRingEnd ℂ) z=_
  rw [Complex.ofReal_pow]
  exact Complex.mul_conj' z

/-- Exact finite grid Parseval; the mesh is chosen to separate all
actual correlation frequencies, not an approximation of an integral. -/
theorem finite_grid_parseval (p:Laurent)(N:ℕ)(hN:N≠0)
    (hsep:∀ k∈supp (p*reflect p),k.natAbs<N):
    (∑ j ∈ Finset.range N,‖evalL p (root N^j) (norm_one_ne_zero (sample_norm N j))‖^2)=
      (N:ℝ)*l2Sq p := by
  have H:=grid_extract (p*reflect p) N hN 0 (by simpa using hsep)
  simp only [neg_zero,zpow_zero,mul_one,coef_norm_square] at H
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
  calc
    _ = ∑ j ∈ Finset.range N,evalL (p*reflect p) (root N^j) (norm_one_ne_zero (sample_norm N j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [eval_mul,eval_reflect p _ (sample_norm N j),complex_mul_star_normsq]
    _ = _:=H

/-- True circle-sup multiplier bound for finite Fourier sequences. -/
theorem finite_l2_multiplier (p q:Laurent)(B:ℝ)(hB:CircleBound p B):
    ‖l2Emb (p*q)‖≤B*‖l2Emb q‖ := by
  let U:=supp ((p*q)*reflect (p*q))
  let V:=supp (q*reflect q)
  let N:=U.sup Int.natAbs+V.sup Int.natAbs+1
  have hN:0<N:=by dsimp [N];omega
  have hU:∀ k∈U,k.natAbs<N:=by
    intro k hk
    have hh:=Finset.le_sup (f:=Int.natAbs) hk
    dsimp [N]
    omega
  have hV:∀ k∈V,k.natAbs<N:=by
    intro k hk
    have hh:=Finset.le_sup (f:=Int.natAbs) hk
    dsimp [N]
    omega
  have H1:=finite_grid_parseval (p*q) N hN.ne' hU
  have H2:=finite_grid_parseval q N hN.ne' hV
  have hB0:0≤B:=circle_nonneg hB
  have H:(N:ℝ)*l2Sq (p*q)≤B^2*((N:ℝ)*l2Sq q) := by
    rw [←H1,←H2,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [eval_mul,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hB _ (sample_norm N j)) 2) (sq_nonneg _)
  have H':l2Sq (p*q)≤B^2*l2Sq q := by
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hN : 0<(N:ℝ))
    convert H using 1 <;> ring
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB0 (norm_nonneg _))).mp
  rw [mul_pow,l2Emb_norm_sq,l2Emb_norm_sq]
  exact H'

lemma l2Emb_pair_component (p q:LoopPair):
    ‖l2Emb p.a-l2Emb q.a‖^2≤pairL2Sq (pairSub p q) ∧
      ‖l2Emb p.b-l2Emb q.b‖^2≤pairL2Sq (pairSub p q) := by
  rw [←l2Emb_sub,←l2Emb_sub,l2Emb_norm_sq,l2Emb_norm_sq]
  change l2Sq (p.a-q.a)≤l2Sq (p.a-q.a)+l2Sq (p.b-q.b) ∧
    l2Sq (p.b-q.b)≤l2Sq (p.a-q.a)+l2Sq (p.b-q.b)
  exact ⟨le_add_of_nonneg_right (l2Sq_nonneg _),le_add_of_nonneg_left (l2Sq_nonneg _)⟩

#print axioms l2_norm_sq
#print axioms finite_grid_parseval
#print axioms finite_l2_multiplier
end BaxterNLFT
end
