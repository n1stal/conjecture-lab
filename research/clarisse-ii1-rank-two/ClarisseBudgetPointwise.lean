module
public import ClarisseScalar

@[expose] public section
open Finset Matrix
open scoped BigOperators
namespace ClarisseK2
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

def capRatio (q c x:ℝ):ℝ:=min 1 (Real.sqrt (q/(c*x)))
def capBudget (q c x:ℝ):ℝ:=
  c*(1-capRatio q c x)^2/((c-1)*(2-c*(capRatio q c x)^2))
def penalty (a x:ℝ):ℝ:=2*a^2*x^2/((a-1)*(1+2*a*x))

theorem capRatio_nonneg {q c x:ℝ}(hq:0<q)(hc:0<c)(hx:0<x):
    0≤capRatio q c x:=le_min (by norm_num) (Real.sqrt_nonneg _)
theorem capRatio_le_one (q c x:ℝ):capRatio q c x≤1:=min_le_left _ _
theorem capRatio_sq_le {q c x:ℝ}(hq:0<q)(hc:0<c)(hx:0<x):
    (capRatio q c x)^2≤q/(c*x):=by
  have h:capRatio q c x≤Real.sqrt (q/(c*x)):=min_le_right _ _
  have hsq:=mul_le_mul h h (capRatio_nonneg hq hc hx) (Real.sqrt_nonneg _)
  rw [←pow_two,←pow_two,Real.sq_sqrt (by positivity)] at hsq
  exact hsq
theorem capRatio_one {q c x:ℝ}(hq:0<q)(hc:0<c)(hx:0<x)(h:x≤q/c):
    capRatio q c x=1:=by
  unfold capRatio
  apply min_eq_left
  apply (Real.le_sqrt (by norm_num :0≤(1:ℝ)) (by positivity)).2
  rw [one_pow]
  apply (le_div_iff₀ (mul_pos hc hx)).2
  have hh: x*c≤q:=(le_div_iff₀ hc).1 h
  linarith
theorem capRatio_lt_one {q c x:ℝ}(hq:0<q)(hc:0<c)(hx:0<x)(h:q/c<x):
    capRatio q c x=Real.sqrt (q/(c*x)) ∧ capRatio q c x<1:=by
  have hq1:q/(c*x)<1:=by
    apply (div_lt_one (mul_pos hc hx)).2
    have hh:q<x*c:=(div_lt_iff₀ hc).1 h
    linarith
  have hh:Real.sqrt (q/(c*x))<1:=by
    apply (Real.sqrt_lt (by positivity) (by norm_num :0≤(1:ℝ))).2
    simpa using hq1
  have e:capRatio q c x=Real.sqrt (q/(c*x)):=min_eq_right hh.le
  exact ⟨e,e.symm ▸ hh⟩
theorem capBudget_zero {q c x:ℝ}(hq:0<q)(hc:0<c)(hx:0<x)(h:x≤q/c):
    capBudget q c x=0:=by simp [capBudget,capRatio_one hq hc hx h]
theorem capBudget_nonneg {q c x:ℝ}(hq:0<q)(hc:1<c)(hc2:c≤2)(hx:0<x):
    0≤capBudget q c x:=by
  have r0:=capRatio_nonneg hq (by linarith :0<c) hx
  have r1:=capRatio_le_one q c x
  have r2:(capRatio q c x)^2≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr r1) (show 0≤1+capRatio q c x by linarith)]
  have hd:0≤2-c*(capRatio q c x)^2:=by
    nlinarith [mul_nonneg (show 0≤c by linarith) (sub_nonneg.mpr r2)]
  unfold capBudget
  exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (mul_nonneg (by linarith) hd)
theorem capBudget_A_eq (q x:ℝ):capBudget q (3/2) x=budgetAForm (capRatio q (3/2) x):=by
  let t:=capRatio q (3/2) x
  change (3/2)*(1-t)^2/((3/2-1)*(2-(3/2)*t^2))=6*(1-t)^2/(4-3*t^2)
  have t0:0≤t:=le_min (by norm_num) (Real.sqrt_nonneg _)
  have t1:t≤1:=min_le_left _ _
  have ts:t^2≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr t1) (show 0≤1+t by linarith)]
  have hp:0<4-3*t^2:=by linarith
  have he:((3/2:ℝ)-1)*(2-(3/2)*t^2)=(4-3*t^2)/4:=by ring
  rw [he]
  field_simp [ne_of_gt hp]
  ring
theorem capBudget_B_eq {q x:ℝ}(hq:0<q)(hx:0<x)(h:q/2<x):
    capBudget q 2 x=(1-capRatio q 2 x)/(1+capRatio q 2 x):=by
  have r0:=capRatio_nonneg hq (by norm_num :0<(2:ℝ)) hx
  have r1:capRatio q 2 x<1:=(capRatio_lt_one hq (by norm_num) hx h).2
  have hn:(capRatio q 2 x)≠1:=ne_of_lt r1
  have hp:0<1+capRatio q 2 x:=by linarith
  have hd:0<2-2*(capRatio q 2 x)^2:=by nlinarith [mul_pos (show 0<1-capRatio q 2 x by linarith) hp]
  have h1:0<1-(capRatio q 2 x)^2:=by linarith
  unfold capBudget
  field_simp [ne_of_gt hp,ne_of_gt hd,ne_of_gt h1]
  ring

theorem capBudget_A_low {a x:ℝ}(ha:1<a)(ha2:a≤2)(hx:0<x):
    capBudget (2/(14-a)) (3/2) x≤penalty a x:=by
  let q:ℝ:=2/(14-a)
  have ap:0<a:=by linarith
  have h14:0<14-a:=by linarith
  have qp:0<q:=by dsimp [q];positivity
  by_cases h:x≤q/(3/2)
  · rw [show 2/(14-a)=q by rfl,capBudget_zero qp (by norm_num) hx h]
    unfold penalty
    positivity
  have h':q/(3/2)<x:=lt_of_not_ge h
  let u:ℝ:=capRatio q (3/2) x
  have eu:u=Real.sqrt (q/((3/2)*x)):=(capRatio_lt_one qp (by norm_num) hx h').1
  have up:0<u:=by rw [eu];apply Real.sqrt_pos_of_pos;positivity
  have u1:u≤1:=capRatio_le_one _ _ _
  have us:u^2=q/((3/2)*x):=by rw [eu,Real.sq_sqrt (by positivity)]
  have ux:u^2*x=4/(3*(14-a)):=by rw [us];dsimp [q];field_simp [ne_of_gt hx,ne_of_gt h14];ring
  have xx:x=4/(3*(14-a)*u^2):=by
    apply (eq_div_iff (by positivity :3*(14-a)*u^2≠0)).2
    have hh:0<3*(14-a):=by positivity
    have he: (u^2*x)*(3*(14-a))=4:=by rw [ux];field_simp
    nlinarith only [he]
  rw [show 2/(14-a)=q by rfl,capBudget_A_eq]
  have low:=budgetA_low_form ha ha2 up u1
  dsimp at low
  change budgetAForm u≤penalty a x
  apply low.trans
  unfold penalty
  rw [xx]
  have hs:0<4*a/(3*(14-a)):=by positivity
  have hd:0<u^2+2*(4*a/(3*(14-a))):=by positivity
  have hden:0<1+2*a*(4/(3*(14-a)*u^2)):=by positivity
  apply le_of_eq
  field_simp [ne_of_gt h14,ne_of_gt up,ne_of_gt hd,ne_of_gt hden,ne_of_gt (show 0<a-1 by linarith)]

theorem capBudget_A_high {q x:ℝ}(hq:1/6≤q)(hx:0<x)(h:q/(3/2)<x):
    capBudget q (3/2) x≤(3/2)*x-1/8:=by
  have qp:0<q:=by linarith
  have hx9:1/9<x:=by linarith
  let t:=Real.sqrt x
  have tp:0<t:=Real.sqrt_pos_of_pos hx
  have ts:t^2=x:=Real.sq_sqrt hx.le
  have t1:1/3≤t:=by
    have tt:(1/3:ℝ)^2≤x:=by linarith
    exact (Real.le_sqrt (by norm_num) hx.le).2 tt
  let u:=capRatio q (3/2) x
  have eu:u=Real.sqrt (q/((3/2)*x)):=(capRatio_lt_one qp (by norm_num) hx h).1
  have u1:u≤1:=capRatio_le_one _ _ _
  have u0:0≤u:=capRatio_nonneg qp (by norm_num) hx
  have hl:1/(3*t)≤u:=by
    rw [eu]
    apply (Real.le_sqrt (by positivity) (by positivity :0≤q/((3/2)*x))).2
    · have eq:(1/(3*t))^2=1/(9*x):=by rw [←ts];field_simp [ne_of_gt tp];ring
      rw [eq]
      apply (div_le_div_iff₀ (by positivity :0<9*x) (by positivity :0<(3/2)*x)).2
      nlinarith [mul_nonneg (show 0≤q-1/6 by linarith) hx.le]
  rw [capBudget_A_eq]
  change budgetAForm u≤_
  calc
    _≤budgetAForm (1/(3*t)):=budgetA_decreasing (by positivity) hl u1
    _≤(3/2)*t^2-1/8:=budgetA_tangent t1
    _=_:=by rw [ts]

theorem capBudget_B_high {q x:ℝ}(hq:1/6≤q)(hx:0<x)(h:q/2<x):
    capBudget q 2 x≤(2/3)*x+1/9:=by
  have qp:0<q:=by linarith
  let t:=Real.sqrt (12*x)
  have tp:0<t:=Real.sqrt_pos_of_pos (by positivity)
  have ts:t^2=12*x:=Real.sq_sqrt (by positivity)
  let u:=capRatio q 2 x
  have eu:u=Real.sqrt (q/(2*x)):=(capRatio_lt_one qp (by norm_num) hx h).1
  have u0:0≤u:=capRatio_nonneg qp (by norm_num) hx
  have hu:1/t≤u:=by
    rw [eu]
    apply (Real.le_sqrt (by positivity) (by positivity :0≤q/(2*x))).2
    have eq:(1/t)^2=1/(12*x):=by rw [←ts];field_simp [ne_of_gt tp]
    rw [eq]
    apply (div_le_div_iff₀ (by positivity :0<12*x) (by positivity :0<2*x)).2
    nlinarith [mul_nonneg (show 0≤q-1/6 by linarith) hx.le]
  rw [capBudget_B_eq qp hx h]
  change (1-u)/(1+u)≤_
  have eq:(1-1/t)/(1+1/t)=(t-1)/(t+1):=by field_simp [ne_of_gt tp]
  calc
    _≤(1-1/t)/(1+1/t):=by
      apply (div_le_div_iff₀ (by linarith :0<1+u) (by positivity :0<1+1/t)).2
      nlinarith only [hu]
    _=_:=eq
    _≤(t^2+2)/18:=budgetB_tangent tp.le
    _=_:=by rw [ts];ring

#print axioms capBudget_A_low
#print axioms capBudget_A_high
#print axioms capBudget_B_high
end
end ClarisseK2

