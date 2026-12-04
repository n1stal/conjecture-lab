module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Exact scalar root and strict purity identities. -/
namespace C19
noncomputable section
open Set
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option maxHeartbeats 400000

def fullRootFn (L : ℕ) (q : ℝ) : ℝ :=
  q * (q^L)^5 - (1 + q^L + (q^L)^2)

theorem fullRootFn_one (L : ℕ) : fullRootFn L 1 = -2 := by
  simp [fullRootFn]; norm_num

theorem fullRootFn_two (L : ℕ) (hL : 1 ≤ L) : 0 < fullRootFn L 2 := by
  let x : ℝ := 2^L
  have hx : 2 ≤ x := by
    simpa [x] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hL
  have hx1 : 1 ≤ x := by linarith
  have h53 : x^3 ≤ x^5 := pow_le_pow_right₀ hx1 (by decide)
  have h32 : 2*x^2 ≤ x^3 := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)]
  have h21 : x ≤ x^2 := by nlinarith [mul_nonneg (show 0≤x by linarith) (sub_nonneg.mpr hx1)]
  have h22 : 1 ≤ x^2 := by nlinarith
  change 0 < 2*x^5 - (1+x+x^2)
  nlinarith

theorem fullRoot_exists (L : ℕ) (hL : 1 ≤ L) :
    ∃ q : ℝ, 1 < q ∧ q * (q^L)^5 = 1+q^L+(q^L)^2 := by
  let f := fullRootFn L
  have hcont : Continuous f := by unfold f fullRootFn; fun_prop
  have h1 : f 1 < 0 := by simp [f, fullRootFn_one]
  have h2 : 0 < f 2 := fullRootFn_two L hL
  have hx : (0:ℝ) ∈ Icc (f 1) (f 2) := ⟨h1.le,h2.le⟩
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2) hcont.continuousOn hx
  have hq1 : 1 < q := by
    by_contra! hn
    have hq' : q = 1 := le_antisymm hn hq.1
    subst q
    exact h1.ne he
  refine ⟨q,hq1,?_⟩
  change q*(q^L)^5 - (1+q^L+(q^L)^2)=0 at he
  linarith

/-- General exact comparison of a single changed unnormalized probability. -/
def oneVarPurity (A B y : ℝ) : ℝ := (A+y^2)/(B+y)^2

def purityCrossNumerator (A B y z : ℝ) : ℝ :=
  A*(2*B+y+z)-B^2*(y+z)-2*B*y*z

theorem oneVarPurity_diff (A B y z : ℝ) (hy : B+y ≠ 0) (hz : B+z ≠ 0) :
    oneVarPurity A B y - oneVarPurity A B z =
       (z-y)*purityCrossNumerator A B y z /
        ((B+y)^2*(B+z)^2) := by
  unfold oneVarPurity purityCrossNumerator
  field_simp
  ring

theorem oneVarPurity_strict (A B y z : ℝ)
    (hy : 0 < B+y) (hz : 0 < B+z) (hyz : y<z)
    (hc : 0 < purityCrossNumerator A B y z) :
    oneVarPurity A B z < oneVarPurity A B y := by
  have he := oneVarPurity_diff A B y z hy.ne' hz.ne'
  have hprod : 0 < (z-y)*purityCrossNumerator A B y z :=
    mul_pos (sub_pos.mpr hyz) hc
  have hden : 0 < (B+y)^2*(B+z)^2 := mul_pos (pow_pos hy _) (pow_pos hz _)
  have hd := div_pos hprod hden
  rw [← he] at hd
  linarith

def fullA (q x : ℝ) : ℝ := 1+x^2+(q*x^3)^2
def fullB (q x : ℝ) : ℝ := 1+x+q*x^3

theorem full_purity_identity (q x : ℝ) (hx : 0<x)
    (h : q*x^5=1+x+x^2) :
    x^7 * purityCrossNumerator (fullA q x) (fullB q x) (x^2) (q*x^2) =
      (1+x+x^2-x^5)*(2*x+2*x^2+4*x^3+2*x^4+2*x^5) := by
  have hq : q=(1+x+x^2)/x^5 := (eq_div_iff (pow_ne_zero _ hx.ne')).2 h
  rw [hq]
  unfold purityCrossNumerator fullA fullB
  field_simp
  ring

theorem full_last_purity (q x : ℝ) (hq : 1<q) (hx : 0<x)
    (h : q*x^5=1+x+x^2) :
    oneVarPurity (fullA q x) (fullB q x) (q*x^2) <
      oneVarPurity (fullA q x) (fullB q x) (x^2) := by
  have hqp : 0<q := by linarith
  have hx2 : 0<x^2 := pow_pos hx _
  have hy : 0 < fullB q x+x^2 := by unfold fullB; positivity
  have hz : 0 < fullB q x+q*x^2 := by unfold fullB; positivity
  have hyz : x^2<q*x^2 := by nlinarith [mul_pos (sub_pos.mpr hq) hx2]
  have ha : 0 < 1+x+x^2-x^5 := by
    nlinarith [mul_pos (sub_pos.mpr hq) (pow_pos hx 5)]
  have hb : 0 < 2*x+2*x^2+4*x^3+2*x^4+2*x^5 := by positivity
  have he := full_purity_identity q x hx h
  have hmul : 0 < x^7 * purityCrossNumerator (fullA q x) (fullB q x) (x^2) (q*x^2) := by
    rw [he]; exact mul_pos ha hb
  have hc : 0<purityCrossNumerator (fullA q x) (fullB q x) (x^2) (q*x^2) :=
    pos_of_mul_pos_right hmul (pow_nonneg hx.le _)
  exact oneVarPurity_strict _ _ _ _ hy hz hyz hc

def mixedA (q x : ℝ) : ℝ := 1+x^2+x^4+q^2*x^8+q^2*x^10
def mixedB (q x : ℝ) : ℝ := 1+x+x^2+q*x^4+q*x^5

theorem mixed_purity_identity (q x : ℝ) (hx : 0<x)
    (h : q*x^7=1+x^2) :
    x^10 * purityCrossNumerator (mixedA q x) (mixedB q x) (x^3) (q*x^3) =
      (1+x^2-x^7)*(2*x^2+4*x^4+4*x^6+2*x^8) := by
  have hq : q=(1+x^2)/x^7 := (eq_div_iff (pow_ne_zero _ hx.ne')).2 h
  rw [hq]
  unfold purityCrossNumerator mixedA mixedB
  field_simp
  ring

theorem mixed_last_purity (q x : ℝ) (hq : 1<q) (hx : 0<x)
    (h : q*x^7=1+x^2) :
    oneVarPurity (mixedA q x) (mixedB q x) (q*x^3) <
      oneVarPurity (mixedA q x) (mixedB q x) (x^3) := by
  have hqp : 0<q := by linarith
  have hx3 : 0<x^3 := pow_pos hx _
  have hy : 0 < mixedB q x+x^3 := by unfold mixedB; positivity
  have hz : 0 < mixedB q x+q*x^3 := by unfold mixedB; positivity
  have hyz : x^3<q*x^3 := by nlinarith [mul_pos (sub_pos.mpr hq) hx3]
  have ha : 0 < 1+x^2-x^7 := by nlinarith [mul_pos (sub_pos.mpr hq) (pow_pos hx 7)]
  have hb : 0 < 2*x^2+4*x^4+4*x^6+2*x^8 := by positivity
  have he := mixed_purity_identity q x hx h
  have hmul : 0 < x^10 * purityCrossNumerator (mixedA q x) (mixedB q x) (x^3) (q*x^3) := by
    rw [he]; exact mul_pos ha hb
  have hc : 0<purityCrossNumerator (mixedA q x) (mixedB q x) (x^3) (q*x^3) :=
    pos_of_mul_pos_right hmul (pow_nonneg hx.le _)
  exact oneVarPurity_strict _ _ _ _ hy hz hyz hc

#print axioms fullRoot_exists
#print axioms full_last_purity
#print axioms mixed_last_purity
end
end C19
