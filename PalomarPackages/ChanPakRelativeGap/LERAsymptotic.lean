module
public import LERExact
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
@[expose] public section
open Finset
namespace LER
set_option linter.unusedSectionVars false
lemma log_product_bound {d:ℝ} (hd:1<d) :
    Real.log d * Real.log (Real.log d) ≤ 16*Real.sqrt d := by
  have hlog:0<Real.log d:=Real.log_pos hd
  have hdpos:0<d:=by linarith
  have hquarter:0≤d^(1/(4:ℝ)):=Real.rpow_nonneg hdpos.le _
  have hlogbound := Real.log_le_rpow_div hdpos.le (show (0:ℝ)<1/4 by norm_num)
  have hlogbound':Real.log d≤4*d^(1/(4:ℝ)):=by linarith
  have hloglog := Real.log_le_sub_one_of_pos hlog
  have hsq: d^(1/(4:ℝ))*d^(1/(4:ℝ))=Real.sqrt d:=by
    rw [←Real.rpow_add hdpos,Real.sqrt_eq_rpow]
    norm_num
  calc
    Real.log d*Real.log (Real.log d) ≤ Real.log d * Real.log d :=
      mul_le_mul_of_nonneg_left (by linarith) hlog.le
    _ ≤ (4*d^(1/(4:ℝ)))*(4*d^(1/(4:ℝ))) :=
      mul_le_mul hlogbound' hlogbound' hlog.le (by positivity)
    _ = 16*Real.sqrt d := by rw [←hsq];ring
lemma large_denominator (C:ℝ) (hC:0≤C) :
    ∃ c:ℕ,0<c ∧ ((c:ℝ)+1)/c+C*Real.log ((c:ℝ)+1)*Real.log (Real.log ((c:ℝ)+1)) < (c:ℝ)+1 := by
  obtain ⟨c,hc⟩ := exists_nat_gt ((16*C+4)^2)
  have hC4:0<16*C+4:=by linarith
  have hcpos:0<(c:ℝ):=lt_of_le_of_lt (sq_nonneg _) hc
  have hcn:0<c:=by exact_mod_cast hcpos
  have hc1:1≤(c:ℝ):=by exact_mod_cast hcn
  let d:(ℝ):=(c:ℝ)+1
  have hd:1<d:=by dsimp [d];linarith
  have hdsq: (Real.sqrt d)^2=d:=Real.sq_sqrt (by linarith)
  have hds:0≤Real.sqrt d:=Real.sqrt_nonneg _
  have hds' : 16*C+4<Real.sqrt d:=by
    by_contra! h
    have hmul:=mul_le_mul h h hds hC4.le
    dsimp [d] at hdsq
    nlinarith
  have hlog := log_product_bound hd
  have hscaled:=mul_le_mul_of_nonneg_left hlog hC
  have hratio:d/(c:ℝ)≤2:=by
    apply (div_le_iff₀ hcpos).mpr
    dsimp [d]
    linarith
  have hlt : 2+16*C*Real.sqrt d<d:=by
    have hprod:=mul_lt_mul_of_pos_right hds' (show 0<Real.sqrt d by linarith)
    nlinarith
  refine ⟨c,hcn,?_⟩
  change d/(c:ℝ)+C*Real.log d*Real.log (Real.log d)<d
  nlinarith
universe u
/-- For every putative absolute error constant, a positive rational ratio of the
form (c+1)/c violates the unrestricted Chan--Pak size bound. -/
theorem unrestricted_core (C:ℝ) (hC:0≤C) :
    ∃ c:ℕ, 0<c ∧
      ∀ (V:Type u) [_hF:Fintype V] [_hP:PartialOrder V] [_hE:DecidableEq V]
      [_hR:DecidableRel (fun a b:V=>a≤b)] (v:V),
      c*extensionCount (univ:Finset V)=(c+1)*extensionCount ((univ:Finset V).erase v) →
      ((c:ℝ)+1)/c+C*Real.log ((c:ℝ)+1)*Real.log (Real.log ((c:ℝ)+1)) < (Fintype.card V:ℝ) := by
  obtain ⟨c,hc,hh⟩:=large_denominator C hC
  refine ⟨c,hc,?_⟩
  intro V hF hP hE hR v hr
  have h := sharp_lower v c (extensionCount_pos _) hr
  exact hh.trans_le (by exact_mod_cast h)
#print axioms unrestricted_core
end LER
