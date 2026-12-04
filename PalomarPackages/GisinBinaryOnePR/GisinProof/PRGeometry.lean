module
public import GisinProof.PRAzimuth
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AllPartialPR
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 3000000
def physicalScore (q:ℝ)(N m:ℕ) :=
  trans q*latSum q N*azSum m +
    2*(2*(m:ℝ)+1)*(1-height q N (2*N))

theorem score_upper {q:ℝ} (hq:0<q) (h1:q<1) (N m:ℕ) (hm:0<m) :
    physicalScore q N m ≤ 8/(bias q*(m:ℝ))+4*(2*(m:ℝ)+1)*(q^2)^N := by
  have hb := bias_pos hq h1
  have ht := trans_pos hq
  have ht1 := trans_le_one q
  have hlat := latSum_nonneg hq N
  have hlb := latSum_bound hq h1 N
  have ha := azSum_nonneg m
  have hab := azSum_bound hm
  have hmr : (0:ℝ)<m := by exact_mod_cast hm
  unfold physicalScore
  have hc : trans q*latSum q N*azSum m≤8/(bias q*(m:ℝ)) := by
    calc
      _ ≤ 1*latSum q N*azSum m := by
        apply mul_le_mul_of_nonneg_right _ ha
        exact mul_le_mul_of_nonneg_right ht1 hlat
      _ ≤ 1*(2/bias q)*azSum m := by
        apply mul_le_mul_of_nonneg_right _ ha
        simpa using hlb
      _ ≤ 1*(2/bias q)*(4/(m:ℝ)) :=
        mul_le_mul_of_nonneg_left hab (by positivity)
      _ = _ := by field_simp; ring
  have he := mul_le_mul_of_nonneg_left (tail_bound q N)
    (show (0:ℝ)≤2*(2*(m:ℝ)+1) by positivity)
  linarith

theorem choose_score_lt {q ε:ℝ} (hq:0<q) (h1:q<1) (hl:0<ε) :
    ∃ N m:ℕ, 0<N ∧ 0<m ∧ physicalScore q N m<ε := by
  have hb:=bias_pos hq h1
  obtain ⟨m,hm⟩:=exists_nat_gt (16/(bias q*ε)+1)
  have hmpos:0<m:=by
    by_contra hn
    have he:m=0:=by omega
    subst m
    have h : (0:ℝ)<16/(bias q*ε) := by positivity
    simp at hm
    linarith
  have hmr : (0:ℝ)<m:=by exact_mod_cast hmpos
  have hc:8/(bias q*(m:ℝ))<ε/2:=by
    apply (div_lt_iff₀ (by positivity : 0<bias q*(m:ℝ))).2
    have hd : 16/(bias q*ε)<(m:ℝ):=by linarith
    have hmul:16<(m:ℝ)*(bias q*ε):=(div_lt_iff₀ (by positivity)).1 hd
    linarith
  have hq2:0≤q^2:=sq_nonneg q
  have hq21:q^2<1:=by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+q by linarith)]
  obtain ⟨N0,hN0⟩ := exists_pow_lt_of_lt_one
    (show 0<ε/(8*(2*(m:ℝ)+1)) by positivity) hq21
  let N:=N0+1
  have hpow:(q^2)^N<ε/(8*(2*(m:ℝ)+1)):=by
    have hle:(q^2)^N≤(q^2)^N0:=by
      dsimp [N]
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) hq21.le
    exact hle.trans_lt hN0
  have he:4*(2*(m:ℝ)+1)*(q^2)^N<ε/2:=by
    have hh: (q^2)^N*(8*(2*(m:ℝ)+1))<ε:=
      (lt_div_iff₀ (by positivity)).1 hpow
    linarith
  refine ⟨N,m,by dsimp [N]; omega,hmpos,?_⟩
  have hu:=score_upper hq h1 N m hmpos
  linarith

theorem choose_small_score {q:ℝ} (hq:0<q) (h1:q<1) :
    ∃ N m:ℕ,0<N ∧ 0<m ∧ physicalScore q N m<loss q :=
  choose_score_lt hq h1 (loss_pos hq)

#print axioms choose_small_score
end AllPartialPR
