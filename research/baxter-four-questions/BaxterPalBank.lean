module
public import NLFTDFT
public import NLFTQuadratic
public import BaxterRS
public import Mathlib.Data.Int.Interval

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

def halfPeriod (r:ℕ):ℕ:=2^(2*r)
def period (r:ℕ):ℕ:=2*halfPeriod r
def radius (r:ℕ):ℕ:=2^r

lemma period_pos (r:ℕ):0<period r:=by unfold period halfPeriod;positivity
lemma period_ge_two (r:ℕ):2≤period r := by
  unfold period halfPeriod
  have :0<(2:ℕ)^(2*r):=by positivity
  omega
lemma radius_pos (r:ℕ):0<radius r := by unfold radius;positivity
lemma period_radius (r:ℕ):period r=2*(radius r)^2 := by
  simp [period,halfPeriod,radius,mul_comm 2 r,pow_mul]
lemma period_radius_real (r:ℕ):(period r:ℝ)=2*(radius r:ℝ)^2 := by
  exact_mod_cast period_radius r

lemma support_shift {p:Laurent}{P:ℤ→Prop}(hp:HasSupport p P)(k:ℤ):
    HasSupport (shift k p) (fun j=>P (j-k)) := by
  intro j hj
  by_contra h
  exact (mem_supp_iff _ _).mp hj (by rw [coef_shift,coef_zero_of_support hp h])

def rsLaurent (r:ℕ):Laurent :=
  polyPart (fun j=>((rsPair (2*r)).1 j.toNat:ℂ)) 0 (halfPeriod r)

lemma rsLaurent_support (r:ℕ):
    HasSupport (rsLaurent r) (fun j=>0≤j ∧ j<(halfPeriod r:ℤ)) := by
  unfold rsLaurent
  simpa using polyPart_support (fun j=>((rsPair (2*r)).1 j.toNat:ℂ)) 0 (halfPeriod r)

lemma rsLaurent_coef (r:ℕ)(j:ℤ):
    coef (rsLaurent r) j=if 0≤j ∧ j<(halfPeriod r:ℤ) then
      ((rsPair (2*r)).1 j.toNat:ℂ) else 0 := by
  simp [rsLaurent,polyPart_coef]

lemma rsLaurent_coef_sign (r:ℕ)(j:ℤ)(h:0≤j ∧ j<(halfPeriod r:ℤ)):
    coef (rsLaurent r) j=1∨coef (rsLaurent r) j= -1 := by
  rw [rsLaurent_coef,ite_eq_left h]
  rcases (rsPair_sign (2*r) j.toNat).1 with hh|hh <;> simp [hh]

lemma rsLaurent_eval (r:ℕ)(z:ℂ)(hz:z≠0):
    evalL (rsLaurent r) z hz=rsPpoly (2*r) z := by
  unfold rsLaurent polyPart rsPpoly halfPeriod
  rw [eval_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [zpow_natCast]

/-- Reversal of the genuine real Rudin--Shapiro coefficients on a
disjoint adjacent block. A real palindromic bank of length p=2*(2^r)^2. -/
def bankPoly (r:ℕ):Laurent :=
  rsLaurent r+shift ((period r:ℤ)-1) (reflect (rsLaurent r))

lemma bank_support (r:ℕ):
    HasSupport (bankPoly r) (fun j=>0≤j ∧ j<(period r:ℤ)) := by
  unfold bankPoly
  apply support_add
  · refine support_weaken (Q:=fun j=>0≤j ∧ j<(period r:ℤ)) (rsLaurent_support r) ?_
    intro j hj
    unfold period
    push_cast
    omega
  · refine support_weaken (Q:=fun j=>0≤j ∧ j<(period r:ℤ))
      (support_shift (support_reflect (rsLaurent_support r)) _) ?_
    intro j hj
    unfold period at *
    push_cast at *
    omega

lemma bank_coef_sign (r:ℕ)(j:ℤ)(h:0≤j ∧ j<(period r:ℤ)):
    coef (bankPoly r) j=1∨coef (bankPoly r) j= -1 := by
  have hp:(period r:ℤ)=2*(halfPeriod r:ℤ):=by simp [period]
  unfold bankPoly
  rw [coef_add,coef_shift,coef_reflect,rsLaurent_coef,rsLaurent_coef]
  by_cases h₁:j<(halfPeriod r:ℤ)
  · rw [ite_eq_left ⟨h.1,h₁⟩,ite_eq_right (by omega)]
    simp only [star_zero,add_zero]
    rcases (rsPair_sign (2*r) j.toNat).1 with hh|hh <;> simp [hh]
  · rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    simp only [zero_add]
    rcases (rsPair_sign (2*r) ((period r:ℤ)-1-j).toNat).1 with hh|hh <;> simp [hh]

lemma bank_reflect (r:ℕ):
    reflect (bankPoly r)=shift (-((period r:ℤ)-1)) (bankPoly r) := by
  unfold bankPoly
  rw [reflect_add,reflect_shift,reflect_reflect]
  have hd (k:ℤ)(P Q:Laurent):shift k (P+Q)=shift k P+shift k Q:=by simp [shift,mul_add]
  rw [hd,shift_add,show (-((period r:ℤ)-1))+((period r:ℤ)-1)=0 by ring,shift_zero]
  ring

lemma bank_eval_bound (r:ℕ)(z:ℂ)(hz:‖z‖=1):
    ‖evalL (bankPoly r) z (norm_one_ne_zero hz)‖≤2*Real.sqrt (period r:ℝ) := by
  unfold bankPoly
  rw [eval_add,eval_shift,eval_reflect _ z hz]
  have he:‖evalL (rsLaurent r) z (norm_one_ne_zero hz)‖≤Real.sqrt (period r:ℝ) := by
    rw [rsLaurent_eval]
    simpa [period,halfPeriod] using rsPpoly_bound (2*r) z hz
  have ht:=norm_add_le (evalL (rsLaurent r) z (norm_one_ne_zero hz))
    (z^((period r:ℤ)-1)*star (evalL (rsLaurent r) z (norm_one_ne_zero hz)))
  rw [norm_mul,norm_zpow,hz,one_zpow,one_mul,norm_star] at ht
  linarith

def bankF (r:ℕ)(k:ℤ):ℂ := coef (bankPoly r) (k%(period r:ℤ))

lemma bankF_sign (r:ℕ)(k:ℤ):bankF r k=1∨bankF r k= -1 := by
  unfold bankF
  exact bank_coef_sign r _ ⟨Int.emod_nonneg _ (by exact_mod_cast (period_pos r).ne'),
    Int.emod_lt_of_pos _ (by exact_mod_cast period_pos r)⟩

@[simp] lemma bankF_norm (r:ℕ)(k:ℤ):‖bankF r k‖=1 := by
  rcases bankF_sign r k with h|h <;> simp [h]

lemma bankF_period (r:ℕ)(k q:ℤ):bankF r (k+q*(period r:ℤ))=bankF r k := by
  unfold bankF
  rw [Int.add_mul_emod_self_right]

lemma bank_actual (r:ℕ):polyPart (bankF r) 0 (period r)=bankPoly r := by
  apply laurent_ext
  intro j
  rw [polyPart_coef,zero_add]
  by_cases h:0≤j ∧ j<(period r:ℤ)
  · rw [ite_eq_left h]
    unfold bankF
    rw [Int.emod_eq_of_lt h.1 h.2]
  · rw [ite_eq_right h,coef_zero_of_support (bank_support r) h]

/-- Absolute autocorrelation bound, proved by finite exact
roots-of-unity Parseval and the Rudin--Shapiro energy identity. -/
theorem bank_auto_bound (r:ℕ):
    Wnorm (bankPoly r*reflect (bankPoly r))≤8*(period r:ℝ)*(radius r:ℝ) := by
  let P:=bankPoly r
  let Q:=P*reflect P
  let p:ℕ:=period r
  let s:ℕ:=radius r
  have hp:0<p:=period_pos r
  have hs:0<s:=radius_pos r
  have hsp:HasSupport Q (fun j=> -(p:ℤ)≤j ∧ j<(p:ℤ)) :=
    support_mul (bank_support r) (support_reflect (bank_support r)) (fun i j hi hj=>by
      dsimp [p]
      omega)
  have hcard:(supp Q).card≤2*p := by
    calc
      _ ≤ (Finset.Ico (-(p:ℤ)) (p:ℤ)).card := Finset.card_le_card (fun i hi=>Finset.mem_Ico.mpr (hsp i hi))
      _ = _ := by rw [Int.card_Ico];omega
  have hcardR:((supp Q).card:ℝ)≤2*(p:ℝ):=by exact_mod_cast hcard
  have hsup:∀ z:ℂ,∀ hz:‖z‖=1,‖evalL Q z (norm_one_ne_zero hz)‖≤4*(p:ℝ) := by
    intro z hz
    dsimp [Q]
    rw [eval_mul,eval_reflect _ z hz,norm_mul,norm_star]
    have he:=bank_eval_bound r z hz
    have hsq:=pow_le_pow_left₀ (norm_nonneg (evalL P z (norm_one_ne_zero hz))) he 2
    change ‖evalL P z (norm_one_ne_zero hz)‖^2≤(2*Real.sqrt (p:ℝ))^2 at hsq
    rw [mul_pow,Real.sq_sqrt (by positivity)] at hsq
    nlinarith
  have hL:=l2Sq_le_circle Q (4*(p:ℝ)) (by positivity) hsup
  have hc:=Wnorm_sq_le_card_l2 Q
  have hb:=mul_le_mul hcardR hL (l2Sq_nonneg Q) (by positivity : 0≤2*(p:ℝ))
  have hpr:(p:ℝ)=2*(s:ℝ)^2:=period_radius_real r
  have hcalc:2*(p:ℝ)*(4*(p:ℝ))^2=(8*(p:ℝ)*(s:ℝ))^2 := by
    calc
      _ = 32*(p:ℝ)^2*(p:ℝ):=by ring
      _ = 32*(p:ℝ)^2*(2*(s:ℝ)^2):=congrArg (fun x:ℝ=>32*(p:ℝ)^2*x) hpr
      _ = _:=by ring
  have hfinal:Wnorm Q^2≤(8*(p:ℝ)*(s:ℝ))^2:=hc.trans (hb.trans_eq hcalc)
  exact (sq_le_sq₀ (Wnorm_nonneg Q) (by positivity)).mp hfinal

#print axioms bank_coef_sign
#print axioms bank_reflect
#print axioms bank_eval_bound
#print axioms bank_actual
#print axioms bank_auto_bound
end BaxterNLFT
end
