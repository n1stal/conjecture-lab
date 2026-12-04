module
public import NegativeShannonCore
public import NegativeFifth

/-! Literal physical Shannon-order stabilizer entropy and its one-pair
permutation counterexample. -/
@[expose] public section
noncomputable section
namespace E27
open scoped BigOperators Classical
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

/-- Sum over all actual Pauli labels of |expectation|² log|expectation|². -/
def actualShannonLogMoment {n} (f:H n→ℝ) : ℝ :=
  ∑a:H n,∑b:H n,∑c:H n,∑d:H n,logTest ‖correlation f a b c d‖

/-- Literal order-one stabilizer Rényi extension, in bits. For a
normalized pure ket the sum of its squared Pauli expectations is the
total Hilbert dimension, so this is its usual stabilizer Shannon entropy. -/
def stabilizerShannon {n} (f:H n→ℝ) : ℝ :=
  -actualShannonLogMoment f / ((Fintype.card (H n):ℝ)^2*Real.log 2)

theorem actualShannonLogMoment_walsh {n} (f:H n→ℝ)(hf:0<normSq f) :
    actualShannonLogMoment f = (Fintype.card (H n):ℝ) *
      (∑a:H n,∑h:H n,logTest (|walshAF f a h|/normSq f)) := by
  classical
  unfold actualShannonLogMoment
  simp_rw [correlation_abs f hf]
  have hz (a b c d:H n) :
      logTest (if a=c then |walshAF f a (b+d)|/normSq f else 0) =
      if c=a then logTest (|walshAF f a (b+d)|/normSq f) else 0 := by
    by_cases h:c=a
    · simp [h]
    · simp [h,Ne.symm h]
  simp_rw [hz]
  have hsums (a b:H n) :
      (∑c:H n,∑d:H n,if c=a then logTest (|walshAF f a (b+d)|/normSq f) else 0) =
        ∑d:H n,logTest (|walshAF f a (b+d)|/normSq f) := by
    rw [Finset.sum_comm]
    simp
  simp_rw [hsums]
  have he (a b:H n) :
      (∑d:H n,logTest (|walshAF f a (b+d)|/normSq f)) =
      ∑h:H n,logTest (|walshAF f a h|/normSq f) :=
    Equiv.sum_comp (Equiv.addLeft b) (fun h=>logTest (|walshAF f a h|/normSq f))
  simp_rw [he]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [Finset.mul_sum]

/-- Exact physical formula: the normalization terms depend only on the
common Schmidt norm, not on the ordering. -/
theorem actualShannonLogMoment_formula {n} (f:H n→ℝ)(hf:0<normSq f) :
    actualShannonLogMoment f =
      (Fintype.card (H n):ℝ) *
        ((1/normSq f)^2*walshLogMoment f+
          logTest (1/normSq f)*((Fintype.card (H n):ℝ)*(normSq f)^2)) := by
  classical
  have he (x:ℝ) :
      logTest (|x|/normSq f) =
      (1/normSq f)^2*logTest x + logTest (1/normSq f)*x^2 := by
    rw [show |x|/normSq f=(1/normSq f)*|x| by ring,
      logTest_mul,logTest_abs,sq_abs]
  have h2 : (∑a:H n,∑h:H n,(walshAF f a h)^2) =
      (Fintype.card (H n):ℝ)*(normSq f)^2 := by
    rw [←absWalshMoment_two]
    unfold absWalshMoment
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro h _
    rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,sq_abs]
  rw [actualShannonLogMoment_walsh f hf]
  congr 1
  simp_rw [he,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [←walshLogMoment,h2]

/-- Pure-state normalization check using exact Pauli Parseval. -/
theorem actualMoment_two_pure {n} (f:H n→ℝ)(hf:0<normSq f) :
    actualMoment f 2=(Fintype.card (H n):ℝ)^2 := by
  rw [actualMoment_walsh f hf 2 (by norm_num),absWalshMoment_two,
    show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  field_simp [hf.ne']

/-- Strict actual Shannon entropy comparison at equal norm. -/
theorem shannon_lt_of_walshLogMoment_lt_same_norm {n} {f g:H n→ℝ}
    (hf:0<normSq f)(hfg:normSq f=normSq g)
    (hW:walshLogMoment f<walshLogMoment g) :
    stabilizerShannon g<stabilizerShannon f := by
  have hg:0<normSq g:=by rw [←hfg];exact hf
  have hd:0<(Fintype.card (H n):ℝ):=by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0:H n)⟩)
  have hm:actualShannonLogMoment f<actualShannonLogMoment g:=by
    rw [actualShannonLogMoment_formula f hf,actualShannonLogMoment_formula g hg,←hfg]
    apply mul_lt_mul_of_pos_left _ hd
    exact add_lt_add_left (mul_lt_mul_of_pos_left hW
      (sq_pos_of_pos (one_div_pos.mpr hf))) _
  have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
  unfold stabilizerShannon
  exact div_lt_div_of_pos_right (neg_lt_neg hm) (mul_pos (sq_pos_of_pos hd) hlog)

/-- At order one the sorted computational basis is strictly suboptimal
for a positive full-support spectrum on two six-qubit systems. -/
theorem shannon_counterexample :
    ∃f:H 6→ℝ,∃π:Equiv.Perm (H 6),
      (∀x,0<f x) ∧ sortedCB f ∧
      stabilizerShannon (f∘π)<stabilizerShannon f := by
  let p:Fin 5:=0
  let v:H 5→ℝ:=circuitV 0
  let vp:H 5→ℝ:=circuitFlip 0 p
  let u:=bankU v
  have hv:∀a,autoCorr vp a=autoCorr v a∨autoCorr vp a=-autoCorr v a :=
    circuit_autocorr_sign (by decide:4≤5) 0 p
  have hV:(∑x:H 5,(v x)^2)=(∑x:H 5,(vp x)^2):=by
    apply Finset.sum_congr rfl
    intro x _
    have he:=congrArg (fun r:ℝ=>r^2)
      (circuitFlip_abs 0 (by norm_num) (by decide:2≤5) p x)
    change (circuitV (n:=5) 0 x)^2=(circuitFlip 0 p x)^2
    simpa only [sq_abs] using he.symm
  have hNorm (t:ℝ):normSq (perturbed (liftWith u v) t)=
      normSq (perturbed (liftWith u vp) t):=by
    change normSq (perturbed (liftSorted (circuitV (n:=5) 0)) t)=_
    have he:=circuit_permute_perturbed 0 (by decide:2≤5) p t
    change perturbed (liftWith u vp) t =
      perturbed (liftSorted v) t ∘ flipPairPerm (axis p) at he
    rw [he,normSq_permute]
  have hW:(∑h:H 5,logTest (vectorWalsh v h))<
      ∑h:H 5,logTest (vectorWalsh vp h):=by
    apply sub_neg.mp
    change (∑h:H 5,logTest (vectorWalsh (circuitV 0) h))-
      (∑h:H 5,logTest (vectorWalsh (circuitFlip 0 p) h))<0
    rw [circuit_difference 0 p logTest]
    exact diffN_logTest_six
  obtain ⟨δ,hδ,hs⟩:=walshLogMoment_lift_lt_near u v vp hv hV hNorm hW
  let t:ℝ:=δ/2
  have ht:0<t:=by dsimp [t];linarith
  have htd:t<δ:=by dsimp [t];linarith
  let f:H 6→ℝ:=perturbed (liftSorted v) t
  let π:=flipPairPerm (axis p)
  have hp:∀x,0<f x:=
    perturbed_pos _ (liftSorted_nonneg v (circuitV_nonneg 0 (by norm_num))) t ht.le
  have hsort:sortedCB f:=
    perturbed_sorted _ (liftSorted_sorted v (circuitV_nonneg 0 (by norm_num))) t ht.le
  have hnorm:0<normSq f:=normSq_pos f ⟨0,(hp 0).ne'⟩
  have hperm:perturbed (liftWith u vp) t=f∘π:=
    circuit_permute_perturbed 0 (by decide:2≤5) p t
  have hm:=hs t ht htd
  change walshLogMoment f<walshLogMoment (perturbed (liftWith u vp) t) at hm
  rw [hperm] at hm
  exact ⟨f,π,hp,hsort,shannon_lt_of_walshLogMoment_lt_same_norm
    hnorm (normSq_permute f π).symm hm⟩

/-- Same witness on actual normalized physical kets with literal local
computational-basis permutations. -/
theorem shannon_physical_counterexample :
    ∃f:H 6→ℝ,∃π:Equiv.Perm (H 6),
      (∀x,0<f x) ∧ sortedCB f ∧
      (∑x:H 6×H 6,‖correlated f x‖^2=1) ∧
      (∑x:H 6×H 6,‖correlated (f∘π) x‖^2=1) ∧
      (∀x:H 6×H 6,correlated (f∘π) x=correlated f (π x.1,π x.2)) ∧
      stabilizerShannon (f∘π)<stabilizerShannon f := by
  obtain ⟨f,π,hp,hsort,hm⟩:=shannon_counterexample
  have hf:0<normSq f:=normSq_pos f ⟨0,(hp 0).ne'⟩
  have hfp:0<normSq (f∘π):=by rw [normSq_permute];exact hf
  exact ⟨f,π,hp,hsort,correlated_norm_one f hf,correlated_norm_one _ hfp,
    correlated_permute f π,hm⟩

#print axioms actualShannonLogMoment_walsh
#print axioms actualShannonLogMoment_formula
#print axioms actualMoment_two_pure
#print axioms shannon_counterexample
#print axioms shannon_physical_counterexample
end E27
end
