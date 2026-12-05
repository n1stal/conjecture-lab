module
public import RootSumMeanProduct
public import RootSumLogMean

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Real Finset Set
open scoped BigOperators

/-- The degree-dependent sharp radius; the exponential form is convenient
for the supporting-line proof. -/
def sharpRadius (n : ℕ) (t : ℝ) := exp (log (1+t)/(n:ℝ))-1

theorem sharpRadius_eq_rpow (n : ℕ) {t : ℝ} (ht : 0<t) :
    sharpRadius n t=(1+t)^(1/(n:ℝ))-1 := by
  unfold sharpRadius
  rw [Real.rpow_def_of_pos (by linarith : 0<1+t)]
  congr 2
  ring

theorem sharpRadius_pos {n : ℕ} (hn : 0<n) {t : ℝ} (ht : 0<t) :
    0<sharpRadius n t := by
  unfold sharpRadius
  apply sub_pos.mpr
  apply Real.one_lt_exp_iff.mpr
  exact div_pos (Real.log_pos (by linarith)) (by exact_mod_cast hn)

/-- The exact lower bound and two strict equality consequences. The root
list retains multiplicities and the distances are literal infimum distances
to the modulus level of the actual polynomial. -/
theorem root_sum_under_bound {n : ℕ} (hn : 0<n) (a : Fin n→ℂ)
    {t : ℝ} (ht : 0<t) (ht1 : t≤1) (ha : ∀i,‖a i‖≤1)
    (hS : (∑ i : Fin n, rootLevelDistance a t i)≤(n:ℝ)*sharpRadius n t) :
    (∑ i : Fin n, rootLevelDistance a t i)=(n:ℝ)*sharpRadius n t ∧
      (∀i,rootLevelDistance a t i=sharpRadius n t) ∧
      (2≤n→∀i,‖a i‖=1) := by
  let α : Fin n→ℝ := rootLevelDistance a t
  let r : Fin n→ℝ := fun i=>1+α i
  let β : Fin n→ℝ := fun i=>log (r i)/2
  let S := ∑ i : Fin n, α i
  let T := ∑ i : Fin n, β i
  let A := 1+S/(n:ℝ)
  let q := exp (log (1+t)/(n:ℝ))
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hα (i : Fin n) : 0<α i := rootLevelDistance_pos hn a ht i
  have hr1 (i : Fin n) : 1<r i := by dsimp [r]; linarith [hα i]
  have hr (i : Fin n) : 0<r i := (zero_lt_one: (0:ℝ)<1).trans (hr1 i)
  have hβ (i : Fin n) : 0<β i := div_pos (log_pos (hr1 i)) (by norm_num)
  have hS0 : 0≤S := sum_nonneg fun i _=>(hα i).le
  have hA : 0<A := by dsimp [A]; positivity
  have hq : 0<q := exp_pos _
  have hrmean : (∑ i : Fin n, r i)=(n:ℝ)*A := by
    dsimp [r,A,S]
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    field_simp [hn0.ne']
  have hAq : A≤q := by
    change S≤(n:ℝ)*(q-1) at hS
    have hh := (div_le_iff₀ hn0).mpr (show S≤(q-1)*(n:ℝ) by simpa [mul_comm] using hS)
    dsimp [A]
    linarith
  have hmean := log_mean hn r hr A hA hrmean
  have hsumβ : 2*T = ∑ i : Fin n, log (r i) := by
    dsimp [T,β]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have hlogq : (n:ℝ)*log q=log (1+t) := by
    dsimp [q]
    rw [log_exp]
    field_simp [hn0.ne']
  have hlogA : (n:ℝ)*log A≤log (1+t) := by
    rw [←hlogq]
    exact mul_le_mul_of_nonneg_left (log_le_log hA hAq) hn0.le
  have hTle : 2*T≤log (1+t) := by linarith [hmean.1]
  have hTsmall : T<7/20 := by
    have hlog2 := Real.log_two_lt_d9
    have hlog : log (1+t)≤log 2 :=
      log_le_log (by linarith) (by linarith)
    linarith
  obtain ⟨b,hb,hlevel⟩ := rootLevelDistance_attained hn a ht
  have hdis (i : Fin n) : ‖b i-a i‖=distanceFactor (β i) := by
    rw [hb i,distanceFactor_eq_radial]
    have he : radial (β i)=r i := by
      unfold radial
      dsimp [β]
      rw [show 2*(log (r i)/2)=log (r i) by ring,Real.exp_log (hr i)]
    rw [he]
    dsimp [r,α]
    ring
  have hbound := level_bound_if_small_log hn a b β hβ t ht ha hdis hlevel hTsmall
  change t≤exp (2*T)-1 ∧ (2≤n→(∃i,‖a i‖<1)→t<exp (2*T)-1) at hbound
  have hTge : log (1+t)≤2*T := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log (by linarith : 0<1+t)]
    linarith [hbound.1]
  have hTeq : 2*T=log (1+t) := le_antisymm hTle hTge
  have hlogAeq : (n:ℝ)*log A=log (1+t) := by linarith [hmean.1]
  have hAeq : A=q := by
    have he : log A=log (1+t)/(n:ℝ) := by
      apply (eq_div_iff hn0.ne').mpr
      simpa [mul_comm] using hlogAeq
    dsimp [q]
    rw [←he,exp_log hA]
  have hSeq : S=(n:ℝ)*(q-1) := by
    have h := congrArg (fun x:ℝ=>x*(n:ℝ)) hAeq
    dsimp [A] at h
    rw [add_mul,one_mul,div_mul_cancel₀ _ hn0.ne'] at h
    linarith
  have hreq (i : Fin n) : r i=A := by
    by_contra hi
    have hh := hmean.2 ⟨i,hi⟩
    linarith
  constructor
  · exact hSeq
  constructor
  · intro i
    have h := hreq i
    rw [hAeq] at h
    dsimp [r,α] at h
    change rootLevelDistance a t i=q-1
    linarith
  · intro hN i
    by_contra hne
    have hi : ‖a i‖<1 := lt_of_le_of_ne (ha i) hne
    have hs := hbound.2 hN ⟨i,hi⟩
    rw [hTeq,Real.exp_log (by linarith : 0<1+t)] at hs
    linarith

/-- Literal exact finite-degree conclusion under the unit-root disk
hypothesis, for every positive subunit modulus level. -/
theorem root_boundary_sum_lower {n : ℕ} (hn : 0<n) (a : Fin n→ℂ)
    {t : ℝ} (ht : 0<t) (ht1 : t≤1) (ha : ∀i,‖a i‖≤1) :
    (n:ℝ)*((1+t)^(1/(n:ℝ))-1) ≤ ∑ i : Fin n, rootLevelDistance a t i := by
  rw [←sharpRadius_eq_rpow n ht]
  by_contra! h
  exact h.ne (root_sum_under_bound hn a ht ht1 ha h.le).1

/-- In particular, the original weaker disk-root clause has the optimal
degree-independent strict positive bound log 2. -/
theorem root_boundary_sum_gt_log_two {n : ℕ} (hn : 0<n)
    (a : Fin n→ℂ) (ha : ∀i,‖a i‖≤1) :
    log 2 < ∑ i : Fin n, rootLevelDistance a 1 i := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have h := root_boundary_sum_lower hn a (t:=1) (by norm_num) (by norm_num) ha
  rw [←sharpRadius_eq_rpow n (t:=1) (by norm_num)] at h
  apply lt_of_lt_of_le ?_ h
  unfold sharpRadius
  norm_num
  have hx : 0<log 2/(n:ℝ) := div_pos (log_pos (by norm_num)) hn0
  have he := Real.add_one_lt_exp (ne_of_gt hx)
  have hmul := mul_lt_mul_of_pos_left he hn0
  have he' : (n:ℝ)*(log 2/(n:ℝ))=log 2 := by field_simp [hn0.ne']
  rw [mul_add,he',mul_one] at hmul
  linarith

#print axioms root_boundary_sum_lower
#print axioms root_boundary_sum_gt_log_two

end Erdos1976RootSum
