module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

set_option maxRecDepth 10000
set_option maxHeartbeats 0

noncomputable section
namespace SchurPisot

private theorem cert_mul_le_one {a b : ℝ} (ha : a≤1) (hb₀ : 0≤b) (hb : b≤1) : a*b≤1 := by
  exact (mul_le_mul_of_nonneg_right ha hb₀).trans (by simpa using hb)


def p1 (a : ℝ) : ℝ := (a^2 + 5*a - 1)/(1-a^2)
def p2 (a : ℝ) : ℝ := -(5*a^4+12*a^3+13*a-5)/(5*a*(2*a^2+5*a-2))
def p3 (a b : ℝ) : ℝ :=
  (25*a^6+125*a^5-10*a^4*b+469*a^4-25*a^3*b+720*a^3+10*a^2*b-469*a^2+125*a-25)/
    ((5*a^3+7*a^2-18*a+5)*(5*a^3+17*a^2+8*a-5))
def step (p c z : ℝ) := (p-c*z)/(1-p*c*z)

def T (a : ℝ) : ℝ := 5 * a ^ 3 + 7 * a ^ 2 - 18 * a + 5

def U (a : ℝ) : ℝ := 5 * a ^ 3 + 17 * a ^ 2 + 8 * a - 5

def V (a : ℝ) : ℝ := a ^ 4 + 2 * a ^ 3 - a ^ 2 + 3 * a - 1

def W (c : ℝ) : ℝ := c ^ 4 + 3 * c ^ 3 + c ^ 2 + 2 * c - 1

def N (a c : ℝ) : ℝ := 5 * a ^ 4 * c ^ 3 + 18 * a ^ 4 * c ^ 2 + 7 * a ^ 4 * c - 5 * a ^ 4 + 5 * a ^ 3 * c ^ 4 + 25 * a ^ 3 * c ^ 3 + 33 * a ^ 3 * c ^ 2 + 4 * a ^ 3 * c - 7 * a ^ 3 + 7 * a ^ 2 * c ^ 4 + 8 * a ^ 2 * c ^ 3 - 51 * a ^ 2 * c ^ 2 - 33 * a ^ 2 * c + 18 * a ^ 2 - 18 * a * c ^ 4 - 59 * a * c ^ 3 - 8 * a * c ^ 2 + 25 * a * c - 5 * a + 5 * c ^ 4 + 18 * c ^ 3 + 7 * c ^ 2 - 5 * c

def D (a c : ℝ) : ℝ := 5 * a ^ 4 * c ^ 4 - 7 * a ^ 4 * c ^ 3 - 18 * a ^ 4 * c ^ 2 - 5 * a ^ 4 * c + 7 * a ^ 3 * c ^ 4 - 4 * a ^ 3 * c ^ 3 - 33 * a ^ 3 * c ^ 2 - 25 * a ^ 3 * c - 5 * a ^ 3 - 18 * a ^ 2 * c ^ 4 + 33 * a ^ 2 * c ^ 3 + 51 * a ^ 2 * c ^ 2 - 8 * a ^ 2 * c - 7 * a ^ 2 + 5 * a * c ^ 4 - 25 * a * c ^ 3 + 8 * a * c ^ 2 + 59 * a * c + 18 * a + 5 * c ^ 3 - 7 * c ^ 2 - 18 * c - 5

def J (a c d : ℝ) : ℝ := -5 * a ^ 4 * c ^ 2 - 5 * a ^ 4 * c * d - 18 * a ^ 4 * c - 5 * a ^ 4 * d ^ 2 - 18 * a ^ 4 * d - 7 * a ^ 4 - 5 * a ^ 3 * c ^ 3 - 5 * a ^ 3 * c ^ 2 * d - 25 * a ^ 3 * c ^ 2 - 5 * a ^ 3 * c * d ^ 2 - 25 * a ^ 3 * c * d - 33 * a ^ 3 * c - 5 * a ^ 3 * d ^ 3 - 25 * a ^ 3 * d ^ 2 - 33 * a ^ 3 * d - 4 * a ^ 3 - 7 * a ^ 2 * c ^ 3 - 7 * a ^ 2 * c ^ 2 * d - 8 * a ^ 2 * c ^ 2 - 7 * a ^ 2 * c * d ^ 2 - 8 * a ^ 2 * c * d + 51 * a ^ 2 * c - 7 * a ^ 2 * d ^ 3 - 8 * a ^ 2 * d ^ 2 + 51 * a ^ 2 * d + 33 * a ^ 2 + 18 * a * c ^ 3 + 18 * a * c ^ 2 * d + 59 * a * c ^ 2 + 18 * a * c * d ^ 2 + 59 * a * c * d + 8 * a * c + 18 * a * d ^ 3 + 59 * a * d ^ 2 + 8 * a * d - 25 * a - 5 * c ^ 3 - 5 * c ^ 2 * d - 18 * c ^ 2 - 5 * c * d ^ 2 - 18 * c * d - 7 * c - 5 * d ^ 3 - 18 * d ^ 2 - 7 * d + 5

def K (a b c : ℝ) : ℝ := -5 * a ^ 3 * c ^ 3 - 18 * a ^ 3 * c ^ 2 - 7 * a ^ 3 * c + 5 * a ^ 3 - 5 * a ^ 2 * b * c ^ 3 - 18 * a ^ 2 * b * c ^ 2 - 7 * a ^ 2 * b * c + 5 * a ^ 2 * b - 5 * a ^ 2 * c ^ 4 - 25 * a ^ 2 * c ^ 3 - 33 * a ^ 2 * c ^ 2 - 4 * a ^ 2 * c + 7 * a ^ 2 - 5 * a * b ^ 2 * c ^ 3 - 18 * a * b ^ 2 * c ^ 2 - 7 * a * b ^ 2 * c + 5 * a * b ^ 2 - 5 * a * b * c ^ 4 - 25 * a * b * c ^ 3 - 33 * a * b * c ^ 2 - 4 * a * b * c + 7 * a * b - 7 * a * c ^ 4 - 8 * a * c ^ 3 + 51 * a * c ^ 2 + 33 * a * c - 18 * a - 5 * b ^ 3 * c ^ 3 - 18 * b ^ 3 * c ^ 2 - 7 * b ^ 3 * c + 5 * b ^ 3 - 5 * b ^ 2 * c ^ 4 - 25 * b ^ 2 * c ^ 3 - 33 * b ^ 2 * c ^ 2 - 4 * b ^ 2 * c + 7 * b ^ 2 - 7 * b * c ^ 4 - 8 * b * c ^ 3 + 51 * b * c ^ 2 + 33 * b * c - 18 * b + 18 * c ^ 4 + 59 * c ^ 3 + 8 * c ^ 2 - 25 * c + 5

def L (a b : ℝ) : ℝ := a ^ 3 + a ^ 2 * b + 2 * a ^ 2 + a * b ^ 2 + 2 * a * b - a + b ^ 3 + 2 * b ^ 2 - b + 3


 theorem T_neg (a : ℝ)
    (hal : ((1 : ℝ) / 3) ≤ a) (hau : a ≤ ((10 : ℝ) / 29))
    : 0 < -T a := by
  let t0 : ℝ := (a-((1 : ℝ) / 3))/((1 : ℝ) / 87)
  have ht0l : 0 ≤ t0 := by dsimp [t0]; exact div_nonneg (sub_nonneg.mpr hal) (by norm_num)
  have ht0u : t0 ≤ 1 := by
    dsimp [t0]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < ((1 : ℝ) / 87))).mpr
    linarith
  have hxt0 : a = ((1 : ℝ) / 3)+((1 : ℝ) / 87)*t0 := by dsimp [t0]; ring
  have hm0 : 0 ≤ 1-(t0^3) := sub_nonneg.mpr (show t0^3 ≤ 1 from pow_le_one₀ ht0l ht0u)
  have hm1 : 0 ≤ 1-(t0^2) := sub_nonneg.mpr (show t0^2 ≤ 1 from pow_le_one₀ ht0l ht0u)
  have h : -T (((1 : ℝ) / 3)+((1 : ℝ) / 87)*t0) = ((7780 : ℝ) / 219501) + (
    ((5 : ℝ) / 658503)*(1-(t0^3)) +
    ((4 : ℝ) / 2523)*(1-(t0^2)) +
    ((35 : ℝ) / 261)*(t0^1)) := by
    unfold T
    ring
  have hh : -T a = ((7780 : ℝ) / 219501) + (
    ((5 : ℝ) / 658503)*(1-(t0^3)) +
    ((4 : ℝ) / 2523)*(1-(t0^2)) +
    ((35 : ℝ) / 261)*(t0^1)) := by
    calc
      -T a = -T (((1 : ℝ) / 3)+((1 : ℝ) / 87)*t0) := by
        rw [hxt0]
      _ = _ := h
  rw [hh]
  positivity


 theorem U_neg (a : ℝ)
    (hal : ((1 : ℝ) / 3) ≤ a) (hau : a ≤ ((10 : ℝ) / 29))
    : 0 < -U a := by
  let t0 : ℝ := (a-((1 : ℝ) / 3))/((1 : ℝ) / 87)
  have ht0l : 0 ≤ t0 := by dsimp [t0]; exact div_nonneg (sub_nonneg.mpr hal) (by norm_num)
  have ht0u : t0 ≤ 1 := by
    dsimp [t0]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < ((1 : ℝ) / 87))).mpr
    linarith
  have hxt0 : a = ((1 : ℝ) / 3)+((1 : ℝ) / 87)*t0 := by dsimp [t0]; ring
  have hm0 : 0 ≤ 1-(t0^3) := sub_nonneg.mpr (show t0^3 ≤ 1 from pow_le_one₀ ht0l ht0u)
  have hm1 : 0 ≤ 1-(t0^2) := sub_nonneg.mpr (show t0^2 ≤ 1 from pow_le_one₀ ht0l ht0u)
  have hm2 : 0 ≤ 1-(t0^1) := sub_nonneg.mpr (show t0^1 ≤ 1 from pow_le_one₀ ht0l ht0u)
  have h : -U (((1 : ℝ) / 3)+((1 : ℝ) / 87)*t0) = ((365 : ℝ) / 24389) + (
    ((5 : ℝ) / 658503)*(1-(t0^3)) +
    ((22 : ℝ) / 7569)*(1-(t0^2)) +
    ((7 : ℝ) / 29)*(1-(t0^1))) := by
    unfold U
    ring
  have hh : -U a = ((365 : ℝ) / 24389) + (
    ((5 : ℝ) / 658503)*(1-(t0^3)) +
    ((22 : ℝ) / 7569)*(1-(t0^2)) +
    ((7 : ℝ) / 29)*(1-(t0^1))) := by
    calc
      -U a = -U (((1 : ℝ) / 3)+((1 : ℝ) / 87)*t0) := by
        rw [hxt0]
      _ = _ := h
  rw [hh]
  positivity


 theorem E_neg (a : ℝ)
    (hal : ((1 : ℝ) / 3) ≤ a) (hau : a ≤ ((10 : ℝ) / 29))
    : 0 < -(2*a^2+5*a-2) := by
  let t0 : ℝ := (a-((1 : ℝ) / 3))/((1 : ℝ) / 87)
  have ht0l : 0 ≤ t0 := by dsimp [t0]; exact div_nonneg (sub_nonneg.mpr hal) (by norm_num)
  have ht0u : t0 ≤ 1 := by
    dsimp [t0]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < ((1 : ℝ) / 87))).mpr
    linarith
  have hxt0 : a = ((1 : ℝ) / 3)+((1 : ℝ) / 87)*t0 := by dsimp [t0]; ring
  have hm0 : 0 ≤ 1-(t0^2) := sub_nonneg.mpr (show t0^2 ≤ 1 from pow_le_one₀ ht0l ht0u)
  have hm1 : 0 ≤ 1-(t0^1) := sub_nonneg.mpr (show t0^1 ≤ 1 from pow_le_one₀ ht0l ht0u)
  have h : -(2*(((1 : ℝ) / 3)+((1 : ℝ) / 87)*t0)^2+5*(((1 : ℝ) / 3)+((1 : ℝ) / 87)*t0)-2) = ((32 : ℝ) / 841) + (
    ((2 : ℝ) / 7569)*(1-(t0^2)) +
    ((19 : ℝ) / 261)*(1-(t0^1))) := by
    ring
  have hh : -(2*a^2+5*a-2) = ((32 : ℝ) / 841) + (
    ((2 : ℝ) / 7569)*(1-(t0^2)) +
    ((19 : ℝ) / 261)*(1-(t0^1))) := by
    calc
      -(2*a^2+5*a-2) = -(2*(((1 : ℝ) / 3)+((1 : ℝ) / 87)*t0)^2+5*(((1 : ℝ) / 3)+((1 : ℝ) / 87)*t0)-2) := by
        rw [hxt0]
      _ = _ := h
  rw [hh]
  positivity


 theorem B40_pos (a : ℝ)
    (hal : ((1 : ℝ) / 3) ≤ a) (hau : a ≤ ((10 : ℝ) / 29))
    : 0 < a^4-6*a^2+5*a-1 := by
  let t0 : ℝ := (a-((1 : ℝ) / 3))/((1 : ℝ) / 87)
  have ht0l : 0 ≤ t0 := by dsimp [t0]; exact div_nonneg (sub_nonneg.mpr hal) (by norm_num)
  have ht0u : t0 ≤ 1 := by
    dsimp [t0]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < ((1 : ℝ) / 87))).mpr
    linarith
  have hxt0 : a = ((1 : ℝ) / 3)+((1 : ℝ) / 87)*t0 := by dsimp [t0]; ring
  have hm2 : 0 ≤ 1-(t0^2) := sub_nonneg.mpr (show t0^2 ≤ 1 from pow_le_one₀ ht0l ht0u)
  have h : (((1 : ℝ) / 3)+((1 : ℝ) / 87)*t0)^4-6*(((1 : ℝ) / 3)+((1 : ℝ) / 87)*t0)^2+5*(((1 : ℝ) / 3)+((1 : ℝ) / 87)*t0)-1 = ((793 : ℝ) / 68121) + (
    ((1 : ℝ) / 57289761)*(t0^4) +
    ((4 : ℝ) / 1975509)*(t0^3) +
    ((16 : ℝ) / 22707)*(1-(t0^2)) +
    ((31 : ℝ) / 2349)*(t0^1)) := by
    ring
  have hh : a^4-6*a^2+5*a-1 = ((793 : ℝ) / 68121) + (
    ((1 : ℝ) / 57289761)*(t0^4) +
    ((4 : ℝ) / 1975509)*(t0^3) +
    ((16 : ℝ) / 22707)*(1-(t0^2)) +
    ((31 : ℝ) / 2349)*(t0^1)) := by
    calc
      a^4-6*a^2+5*a-1 = (((1 : ℝ) / 3)+((1 : ℝ) / 87)*t0)^4-6*(((1 : ℝ) / 3)+((1 : ℝ) / 87)*t0)^2+5*(((1 : ℝ) / 3)+((1 : ℝ) / 87)*t0)-1 := by
        rw [hxt0]
      _ = _ := h
  rw [hh]
  positivity


 theorem smallA_pos (a : ℝ)
    (hal : ((1 : ℝ) / 3) ≤ a) (hau : a ≤ ((3359 : ℝ) / 10000))
    : 0 < 25*a^4+60*a^3-51*a^2-65*a+25 := by
  let t0 : ℝ := (a-((1 : ℝ) / 3))/((77 : ℝ) / 30000)
  have ht0l : 0 ≤ t0 := by dsimp [t0]; exact div_nonneg (sub_nonneg.mpr hal) (by norm_num)
  have ht0u : t0 ≤ 1 := by
    dsimp [t0]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < ((77 : ℝ) / 30000))).mpr
    linarith
  have hxt0 : a = ((1 : ℝ) / 3)+((77 : ℝ) / 30000)*t0 := by dsimp [t0]; ring
  have hm3 : 0 ≤ 1-(t0^1) := sub_nonneg.mpr (show t0^1 ≤ 1 from pow_le_one₀ ht0l ht0u)
  have h : 25*(((1 : ℝ) / 3)+((77 : ℝ) / 30000)*t0)^4+60*(((1 : ℝ) / 3)+((77 : ℝ) / 30000)*t0)^3-51*(((1 : ℝ) / 3)+((77 : ℝ) / 30000)*t0)^2-65*(((1 : ℝ) / 3)+((77 : ℝ) / 30000)*t0)+25 = ((1153 : ℝ) / 270000) + (
    ((35153041 : ℝ) / 32400000000000000)*(t0^4) +
    ((3195731 : ℝ) / 2025000000000)*(t0^3) +
    ((456533 : ℝ) / 2700000000)*(t0^2) +
    ((156541 : ℝ) / 810000)*(1-(t0^1))) := by
    ring
  have hh : 25*a^4+60*a^3-51*a^2-65*a+25 = ((1153 : ℝ) / 270000) + (
    ((35153041 : ℝ) / 32400000000000000)*(t0^4) +
    ((3195731 : ℝ) / 2025000000000)*(t0^3) +
    ((456533 : ℝ) / 2700000000)*(t0^2) +
    ((156541 : ℝ) / 810000)*(1-(t0^1))) := by
    calc
      25*a^4+60*a^3-51*a^2-65*a+25 = 25*(((1 : ℝ) / 3)+((77 : ℝ) / 30000)*t0)^4+60*(((1 : ℝ) / 3)+((77 : ℝ) / 30000)*t0)^3-51*(((1 : ℝ) / 3)+((77 : ℝ) / 30000)*t0)^2-65*(((1 : ℝ) / 3)+((77 : ℝ) / 30000)*t0)+25 := by
        rw [hxt0]
      _ = _ := h
  rw [hh]
  positivity


 theorem D_pos (a c : ℝ)
    (hal : ((3359 : ℝ) / 10000) ≤ a) (hau : a ≤ ((171 : ℝ) / 500))
    (hcl : ((1 : ℝ) / 3) ≤ c) (hcu : c ≤ ((359 : ℝ) / 1000))
    : 0 < D a c := by
  let t0 : ℝ := (a-((3359 : ℝ) / 10000))/((61 : ℝ) / 10000)
  have ht0l : 0 ≤ t0 := by dsimp [t0]; exact div_nonneg (sub_nonneg.mpr hal) (by norm_num)
  have ht0u : t0 ≤ 1 := by
    dsimp [t0]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < ((61 : ℝ) / 10000))).mpr
    linarith
  have hxt0 : a = ((3359 : ℝ) / 10000)+((61 : ℝ) / 10000)*t0 := by dsimp [t0]; ring
  let t1 : ℝ := (c-((1 : ℝ) / 3))/((77 : ℝ) / 3000)
  have ht1l : 0 ≤ t1 := by dsimp [t1]; exact div_nonneg (sub_nonneg.mpr hcl) (by norm_num)
  have ht1u : t1 ≤ 1 := by
    dsimp [t1]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < ((77 : ℝ) / 3000))).mpr
    linarith
  have hxt1 : c = ((1 : ℝ) / 3)+((77 : ℝ) / 3000)*t1 := by dsimp [t1]; ring
  have hm1 : 0 ≤ 1-(t0^4 * t1^3) := sub_nonneg.mpr (cert_mul_le_one (show t0^4 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 3) (show t1^3 ≤ 1 from pow_le_one₀ ht1l ht1u))
  have hm2 : 0 ≤ 1-(t0^4 * t1^2) := sub_nonneg.mpr (cert_mul_le_one (show t0^4 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 2) (show t1^2 ≤ 1 from pow_le_one₀ ht1l ht1u))
  have hm3 : 0 ≤ 1-(t0^4 * t1^1) := sub_nonneg.mpr (cert_mul_le_one (show t0^4 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 1) (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u))
  have hm4 : 0 ≤ 1-(t0^4) := sub_nonneg.mpr (show t0^4 ≤ 1 from pow_le_one₀ ht0l ht0u)
  have hm7 : 0 ≤ 1-(t0^3 * t1^2) := sub_nonneg.mpr (cert_mul_le_one (show t0^3 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 2) (show t1^2 ≤ 1 from pow_le_one₀ ht1l ht1u))
  have hm8 : 0 ≤ 1-(t0^3 * t1^1) := sub_nonneg.mpr (cert_mul_le_one (show t0^3 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 1) (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u))
  have hm9 : 0 ≤ 1-(t0^3) := sub_nonneg.mpr (show t0^3 ≤ 1 from pow_le_one₀ ht0l ht0u)
  have hm10 : 0 ≤ 1-(t0^2 * t1^4) := sub_nonneg.mpr (cert_mul_le_one (show t0^2 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 4) (show t1^4 ≤ 1 from pow_le_one₀ ht1l ht1u))
  have hm13 : 0 ≤ 1-(t0^2 * t1^1) := sub_nonneg.mpr (cert_mul_le_one (show t0^2 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 1) (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u))
  have hm14 : 0 ≤ 1-(t0^2) := sub_nonneg.mpr (show t0^2 ≤ 1 from pow_le_one₀ ht0l ht0u)
  have hm15 : 0 ≤ 1-(t0^1 * t1^4) := sub_nonneg.mpr (cert_mul_le_one (show t0^1 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 4) (show t1^4 ≤ 1 from pow_le_one₀ ht1l ht1u))
  have hm16 : 0 ≤ 1-(t0^1 * t1^3) := sub_nonneg.mpr (cert_mul_le_one (show t0^1 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 3) (show t1^3 ≤ 1 from pow_le_one₀ ht1l ht1u))
  have hm20 : 0 ≤ 1-(t1^4) := sub_nonneg.mpr (show t1^4 ≤ 1 from pow_le_one₀ ht1l ht1u)
  have hm23 : 0 ≤ 1-(t1^1) := sub_nonneg.mpr (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u)
  have h : D (((3359 : ℝ) / 10000)+((61 : ℝ) / 10000)*t0) (((1 : ℝ) / 3)+((77 : ℝ) / 3000)*t1) = ((60562294621919849081978123 : ℝ) / 2000000000000000000000000000) + (
    ((486723416352481 : ℝ) / 162000000000000000000000000000)*(t0^4 * t1^4) +
    ((6321083329253 : ℝ) / 810000000000000000000000000)*(1-(t0^4 * t1^3)) +
    ((1067195886757 : ℝ) / 54000000000000000000000)*(1-(t0^4 * t1^2)) +
    ((267598569007 : ℝ) / 405000000000000000000)*(1-(t0^4 * t1^1)) +
    ((4333748233 : ℝ) / 810000000000000000)*(1-(t0^4)) +
    ((54728457586256839 : ℝ) / 40500000000000000000000000000)*(t0^3 * t1^4) +
    ((3796898594543593 : ℝ) / 202500000000000000000000000)*(t0^3 * t1^3) +
    ((124035615756283 : ℝ) / 13500000000000000000000)*(1-(t0^3 * t1^2)) +
    ((42633987178783 : ℝ) / 101250000000000000000)*(1-(t0^3 * t1^1)) +
    ((1022859688027 : ℝ) / 202500000000000000)*(1-(t0^3)) +
    ((1098937105243615253 : ℝ) / 9000000000000000000000000000)*(1-(t0^2 * t1^4)) +
    ((400588460038132289 : ℝ) / 45000000000000000000000000)*(t0^2 * t1^3) +
    ((1820095911166841 : ℝ) / 3000000000000000000000)*(t0^2 * t1^2) +
    ((556856355387409 : ℝ) / 22500000000000000000)*(1-(t0^2 * t1^1)) +
    ((38192631450971 : ℝ) / 45000000000000000)*(1-(t0^2)) +
    ((141705232406781565907 : ℝ) / 13500000000000000000000000000)*(1-(t0^1 * t1^4)) +
    ((73327951859316478709 : ℝ) / 67500000000000000000000000)*(1-(t0^1 * t1^3)) +
    ((123413166805590893 : ℝ) / 1500000000000000000000)*(t0^1 * t1^2) +
    ((322216125917518679 : ℝ) / 33750000000000000000)*(t0^1 * t1^1) +
    ((12070449006962351 : ℝ) / 67500000000000000)*(t0^1) +
    ((1579953232077514154399 : ℝ) / 162000000000000000000000000000)*(1-(t1^4)) +
    ((755720468483708838187 : ℝ) / 810000000000000000000000000)*(t1^3) +
    ((1131593526330716603 : ℝ) / 54000000000000000000000)*(t1^2) +
    ((999767583823886647 : ℝ) / 405000000000000000000)*(1-(t1^1))) := by
    unfold D
    ring
  have hh : D a c = ((60562294621919849081978123 : ℝ) / 2000000000000000000000000000) + (
    ((486723416352481 : ℝ) / 162000000000000000000000000000)*(t0^4 * t1^4) +
    ((6321083329253 : ℝ) / 810000000000000000000000000)*(1-(t0^4 * t1^3)) +
    ((1067195886757 : ℝ) / 54000000000000000000000)*(1-(t0^4 * t1^2)) +
    ((267598569007 : ℝ) / 405000000000000000000)*(1-(t0^4 * t1^1)) +
    ((4333748233 : ℝ) / 810000000000000000)*(1-(t0^4)) +
    ((54728457586256839 : ℝ) / 40500000000000000000000000000)*(t0^3 * t1^4) +
    ((3796898594543593 : ℝ) / 202500000000000000000000000)*(t0^3 * t1^3) +
    ((124035615756283 : ℝ) / 13500000000000000000000)*(1-(t0^3 * t1^2)) +
    ((42633987178783 : ℝ) / 101250000000000000000)*(1-(t0^3 * t1^1)) +
    ((1022859688027 : ℝ) / 202500000000000000)*(1-(t0^3)) +
    ((1098937105243615253 : ℝ) / 9000000000000000000000000000)*(1-(t0^2 * t1^4)) +
    ((400588460038132289 : ℝ) / 45000000000000000000000000)*(t0^2 * t1^3) +
    ((1820095911166841 : ℝ) / 3000000000000000000000)*(t0^2 * t1^2) +
    ((556856355387409 : ℝ) / 22500000000000000000)*(1-(t0^2 * t1^1)) +
    ((38192631450971 : ℝ) / 45000000000000000)*(1-(t0^2)) +
    ((141705232406781565907 : ℝ) / 13500000000000000000000000000)*(1-(t0^1 * t1^4)) +
    ((73327951859316478709 : ℝ) / 67500000000000000000000000)*(1-(t0^1 * t1^3)) +
    ((123413166805590893 : ℝ) / 1500000000000000000000)*(t0^1 * t1^2) +
    ((322216125917518679 : ℝ) / 33750000000000000000)*(t0^1 * t1^1) +
    ((12070449006962351 : ℝ) / 67500000000000000)*(t0^1) +
    ((1579953232077514154399 : ℝ) / 162000000000000000000000000000)*(1-(t1^4)) +
    ((755720468483708838187 : ℝ) / 810000000000000000000000000)*(t1^3) +
    ((1131593526330716603 : ℝ) / 54000000000000000000000)*(t1^2) +
    ((999767583823886647 : ℝ) / 405000000000000000000)*(1-(t1^1))) := by
    calc
      D a c = D (((3359 : ℝ) / 10000)+((61 : ℝ) / 10000)*t0) (((1 : ℝ) / 3)+((77 : ℝ) / 3000)*t1) := by
        rw [hxt0,hxt1]
      _ = _ := h
  rw [hh]
  positivity


 theorem J_pos (a c d : ℝ)
    (hal : ((3359 : ℝ) / 10000) ≤ a) (hau : a ≤ ((171 : ℝ) / 500))
    (hcl : ((1 : ℝ) / 3) ≤ c) (hcu : c ≤ ((359 : ℝ) / 1000))
    (hdl : ((1 : ℝ) / 3) ≤ d) (hdu : d ≤ ((359 : ℝ) / 1000))
    : 0 < J a c d := by
  let t0 : ℝ := (a-((3359 : ℝ) / 10000))/((61 : ℝ) / 10000)
  have ht0l : 0 ≤ t0 := by dsimp [t0]; exact div_nonneg (sub_nonneg.mpr hal) (by norm_num)
  have ht0u : t0 ≤ 1 := by
    dsimp [t0]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < ((61 : ℝ) / 10000))).mpr
    linarith
  have hxt0 : a = ((3359 : ℝ) / 10000)+((61 : ℝ) / 10000)*t0 := by dsimp [t0]; ring
  let t1 : ℝ := (c-((1 : ℝ) / 3))/((77 : ℝ) / 3000)
  have ht1l : 0 ≤ t1 := by dsimp [t1]; exact div_nonneg (sub_nonneg.mpr hcl) (by norm_num)
  have ht1u : t1 ≤ 1 := by
    dsimp [t1]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < ((77 : ℝ) / 3000))).mpr
    linarith
  have hxt1 : c = ((1 : ℝ) / 3)+((77 : ℝ) / 3000)*t1 := by dsimp [t1]; ring
  let t2 : ℝ := (d-((1 : ℝ) / 3))/((77 : ℝ) / 3000)
  have ht2l : 0 ≤ t2 := by dsimp [t2]; exact div_nonneg (sub_nonneg.mpr hdl) (by norm_num)
  have ht2u : t2 ≤ 1 := by
    dsimp [t2]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < ((77 : ℝ) / 3000))).mpr
    linarith
  have hxt2 : d = ((1 : ℝ) / 3)+((77 : ℝ) / 3000)*t2 := by dsimp [t2]; ring
  have hm0 : 0 ≤ 1-(t0^4 * t1^2) := sub_nonneg.mpr (cert_mul_le_one (show t0^4 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 2) (show t1^2 ≤ 1 from pow_le_one₀ ht1l ht1u))
  have hm1 : 0 ≤ 1-(t0^4 * t1^1 * t2^1) := sub_nonneg.mpr (cert_mul_le_one (cert_mul_le_one (show t0^4 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 1) (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u)) (pow_nonneg ht2l 1) (show t2^1 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm2 : 0 ≤ 1-(t0^4 * t1^1) := sub_nonneg.mpr (cert_mul_le_one (show t0^4 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 1) (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u))
  have hm3 : 0 ≤ 1-(t0^4 * t2^2) := sub_nonneg.mpr (cert_mul_le_one (show t0^4 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht2l 2) (show t2^2 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm4 : 0 ≤ 1-(t0^4 * t2^1) := sub_nonneg.mpr (cert_mul_le_one (show t0^4 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht2l 1) (show t2^1 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm5 : 0 ≤ 1-(t0^4) := sub_nonneg.mpr (show t0^4 ≤ 1 from pow_le_one₀ ht0l ht0u)
  have hm6 : 0 ≤ 1-(t0^3 * t1^3) := sub_nonneg.mpr (cert_mul_le_one (show t0^3 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 3) (show t1^3 ≤ 1 from pow_le_one₀ ht1l ht1u))
  have hm7 : 0 ≤ 1-(t0^3 * t1^2 * t2^1) := sub_nonneg.mpr (cert_mul_le_one (cert_mul_le_one (show t0^3 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 2) (show t1^2 ≤ 1 from pow_le_one₀ ht1l ht1u)) (pow_nonneg ht2l 1) (show t2^1 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm8 : 0 ≤ 1-(t0^3 * t1^2) := sub_nonneg.mpr (cert_mul_le_one (show t0^3 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 2) (show t1^2 ≤ 1 from pow_le_one₀ ht1l ht1u))
  have hm9 : 0 ≤ 1-(t0^3 * t1^1 * t2^2) := sub_nonneg.mpr (cert_mul_le_one (cert_mul_le_one (show t0^3 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 1) (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u)) (pow_nonneg ht2l 2) (show t2^2 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm10 : 0 ≤ 1-(t0^3 * t1^1 * t2^1) := sub_nonneg.mpr (cert_mul_le_one (cert_mul_le_one (show t0^3 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 1) (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u)) (pow_nonneg ht2l 1) (show t2^1 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm11 : 0 ≤ 1-(t0^3 * t1^1) := sub_nonneg.mpr (cert_mul_le_one (show t0^3 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 1) (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u))
  have hm12 : 0 ≤ 1-(t0^3 * t2^3) := sub_nonneg.mpr (cert_mul_le_one (show t0^3 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht2l 3) (show t2^3 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm13 : 0 ≤ 1-(t0^3 * t2^2) := sub_nonneg.mpr (cert_mul_le_one (show t0^3 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht2l 2) (show t2^2 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm14 : 0 ≤ 1-(t0^3 * t2^1) := sub_nonneg.mpr (cert_mul_le_one (show t0^3 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht2l 1) (show t2^1 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm15 : 0 ≤ 1-(t0^3) := sub_nonneg.mpr (show t0^3 ≤ 1 from pow_le_one₀ ht0l ht0u)
  have hm16 : 0 ≤ 1-(t0^2 * t1^3) := sub_nonneg.mpr (cert_mul_le_one (show t0^2 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 3) (show t1^3 ≤ 1 from pow_le_one₀ ht1l ht1u))
  have hm17 : 0 ≤ 1-(t0^2 * t1^2 * t2^1) := sub_nonneg.mpr (cert_mul_le_one (cert_mul_le_one (show t0^2 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 2) (show t1^2 ≤ 1 from pow_le_one₀ ht1l ht1u)) (pow_nonneg ht2l 1) (show t2^1 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm18 : 0 ≤ 1-(t0^2 * t1^2) := sub_nonneg.mpr (cert_mul_le_one (show t0^2 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 2) (show t1^2 ≤ 1 from pow_le_one₀ ht1l ht1u))
  have hm19 : 0 ≤ 1-(t0^2 * t1^1 * t2^2) := sub_nonneg.mpr (cert_mul_le_one (cert_mul_le_one (show t0^2 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 1) (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u)) (pow_nonneg ht2l 2) (show t2^2 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm20 : 0 ≤ 1-(t0^2 * t1^1 * t2^1) := sub_nonneg.mpr (cert_mul_le_one (cert_mul_le_one (show t0^2 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 1) (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u)) (pow_nonneg ht2l 1) (show t2^1 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm21 : 0 ≤ 1-(t0^2 * t1^1) := sub_nonneg.mpr (cert_mul_le_one (show t0^2 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 1) (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u))
  have hm22 : 0 ≤ 1-(t0^2 * t2^3) := sub_nonneg.mpr (cert_mul_le_one (show t0^2 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht2l 3) (show t2^3 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm23 : 0 ≤ 1-(t0^2 * t2^2) := sub_nonneg.mpr (cert_mul_le_one (show t0^2 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht2l 2) (show t2^2 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm24 : 0 ≤ 1-(t0^2 * t2^1) := sub_nonneg.mpr (cert_mul_le_one (show t0^2 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht2l 1) (show t2^1 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm38 : 0 ≤ 1-(t1^2) := sub_nonneg.mpr (show t1^2 ≤ 1 from pow_le_one₀ ht1l ht1u)
  have hm40 : 0 ≤ 1-(t1^1 * t2^1) := sub_nonneg.mpr (cert_mul_le_one (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u) (pow_nonneg ht2l 1) (show t2^1 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm41 : 0 ≤ 1-(t1^1) := sub_nonneg.mpr (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u)
  have hm43 : 0 ≤ 1-(t2^2) := sub_nonneg.mpr (show t2^2 ≤ 1 from pow_le_one₀ ht2l ht2u)
  have hm44 : 0 ≤ 1-(t2^1) := sub_nonneg.mpr (show t2^1 ≤ 1 from pow_le_one₀ ht2l ht2u)
  have h : J (((3359 : ℝ) / 10000)+((61 : ℝ) / 10000)*t0) (((1 : ℝ) / 3)+((77 : ℝ) / 3000)*t1) (((1 : ℝ) / 3)+((77 : ℝ) / 3000)*t2) = ((148060686122090712473 : ℝ) / 4500000000000000000000) + (
    ((82091991289 : ℝ) / 18000000000000000000000)*(1-(t0^4 * t1^2)) +
    ((82091991289 : ℝ) / 18000000000000000000000)*(1-(t0^4 * t1^1 * t2^1)) +
    ((24520984411 : ℝ) / 30000000000000000000)*(1-(t0^4 * t1^1)) +
    ((82091991289 : ℝ) / 18000000000000000000000)*(1-(t0^4 * t2^2)) +
    ((24520984411 : ℝ) / 30000000000000000000)*(1-(t0^4 * t2^1)) +
    ((429221071 : ℝ) / 15000000000000000)*(1-(t0^4)) +
    ((103624316873 : ℝ) / 5400000000000000000000)*(1-(t0^3 * t1^3)) +
    ((103624316873 : ℝ) / 5400000000000000000000)*(1-(t0^3 * t1^2 * t2^1)) +
    ((77485419384373 : ℝ) / 13500000000000000000000)*(1-(t0^3 * t1^2)) +
    ((103624316873 : ℝ) / 5400000000000000000000)*(1-(t0^3 * t1^1 * t2^2)) +
    ((77485419384373 : ℝ) / 13500000000000000000000)*(1-(t0^3 * t1^1 * t2^1)) +
    ((12090453248027 : ℝ) / 22500000000000000000)*(1-(t0^3 * t1^1)) +
    ((103624316873 : ℝ) / 5400000000000000000000)*(1-(t0^3 * t2^3)) +
    ((77485419384373 : ℝ) / 13500000000000000000000)*(1-(t0^3 * t2^2)) +
    ((12090453248027 : ℝ) / 22500000000000000000)*(1-(t0^3 * t2^1)) +
    ((481406499691 : ℝ) / 33750000000000000)*(1-(t0^3)) +
    ((40901027497561 : ℝ) / 5400000000000000000000)*(1-(t0^2 * t1^3)) +
    ((40901027497561 : ℝ) / 5400000000000000000000)*(1-(t0^2 * t1^2 * t2^1)) +
    ((34832528253160561 : ℝ) / 27000000000000000000000)*(1-(t0^2 * t1^2)) +
    ((40901027497561 : ℝ) / 5400000000000000000000)*(1-(t0^2 * t1^1 * t2^2)) +
    ((34832528253160561 : ℝ) / 27000000000000000000000)*(1-(t0^2 * t1^1 * t2^1)) +
    ((1677957117883739 : ℝ) / 45000000000000000000)*(1-(t0^2 * t1^1)) +
    ((40901027497561 : ℝ) / 5400000000000000000000)*(1-(t0^2 * t2^3)) +
    ((34832528253160561 : ℝ) / 27000000000000000000000)*(1-(t0^2 * t2^2)) +
    ((1677957117883739 : ℝ) / 45000000000000000000)*(1-(t0^2 * t2^1)) +
    ((35066447634263 : ℝ) / 67500000000000000)*(t0^2) +
    ((6463621960706141 : ℝ) / 5400000000000000000000)*(t0^1 * t1^3) +
    ((6463621960706141 : ℝ) / 5400000000000000000000)*(t0^1 * t1^2 * t2^1) +
    ((3248442915642471547 : ℝ) / 13500000000000000000000)*(t0^1 * t1^2) +
    ((6463621960706141 : ℝ) / 5400000000000000000000)*(t0^1 * t1^1 * t2^2) +
    ((3248442915642471547 : ℝ) / 13500000000000000000000)*(t0^1 * t1^1 * t2^1) +
    ((283599362667597053 : ℝ) / 22500000000000000000)*(t0^1 * t1^1) +
    ((6463621960706141 : ℝ) / 5400000000000000000000)*(t0^1 * t2^3) +
    ((3248442915642471547 : ℝ) / 13500000000000000000000)*(t0^1 * t2^2) +
    ((283599362667597053 : ℝ) / 22500000000000000000)*(t0^1 * t2^1) +
    ((6214135136282449 : ℝ) / 33750000000000000)*(t0^1) +
    ((6108625526604293 : ℝ) / 5400000000000000000000)*(t1^3) +
    ((6108625526604293 : ℝ) / 5400000000000000000000)*(t1^2 * t2^1) +
    ((229772074629573707 : ℝ) / 54000000000000000000000)*(1-(t1^2)) +
    ((6108625526604293 : ℝ) / 5400000000000000000000)*(t1^1 * t2^2) +
    ((229772074629573707 : ℝ) / 54000000000000000000000)*(1-(t1^1 * t2^1)) +
    ((206539128635155393 : ℝ) / 90000000000000000000)*(1-(t1^1)) +
    ((6108625526604293 : ℝ) / 5400000000000000000000)*(t2^3) +
    ((229772074629573707 : ℝ) / 54000000000000000000000)*(1-(t2^2)) +
    ((206539128635155393 : ℝ) / 90000000000000000000)*(1-(t2^1))) := by
    unfold J
    ring
  have hh : J a c d = ((148060686122090712473 : ℝ) / 4500000000000000000000) + (
    ((82091991289 : ℝ) / 18000000000000000000000)*(1-(t0^4 * t1^2)) +
    ((82091991289 : ℝ) / 18000000000000000000000)*(1-(t0^4 * t1^1 * t2^1)) +
    ((24520984411 : ℝ) / 30000000000000000000)*(1-(t0^4 * t1^1)) +
    ((82091991289 : ℝ) / 18000000000000000000000)*(1-(t0^4 * t2^2)) +
    ((24520984411 : ℝ) / 30000000000000000000)*(1-(t0^4 * t2^1)) +
    ((429221071 : ℝ) / 15000000000000000)*(1-(t0^4)) +
    ((103624316873 : ℝ) / 5400000000000000000000)*(1-(t0^3 * t1^3)) +
    ((103624316873 : ℝ) / 5400000000000000000000)*(1-(t0^3 * t1^2 * t2^1)) +
    ((77485419384373 : ℝ) / 13500000000000000000000)*(1-(t0^3 * t1^2)) +
    ((103624316873 : ℝ) / 5400000000000000000000)*(1-(t0^3 * t1^1 * t2^2)) +
    ((77485419384373 : ℝ) / 13500000000000000000000)*(1-(t0^3 * t1^1 * t2^1)) +
    ((12090453248027 : ℝ) / 22500000000000000000)*(1-(t0^3 * t1^1)) +
    ((103624316873 : ℝ) / 5400000000000000000000)*(1-(t0^3 * t2^3)) +
    ((77485419384373 : ℝ) / 13500000000000000000000)*(1-(t0^3 * t2^2)) +
    ((12090453248027 : ℝ) / 22500000000000000000)*(1-(t0^3 * t2^1)) +
    ((481406499691 : ℝ) / 33750000000000000)*(1-(t0^3)) +
    ((40901027497561 : ℝ) / 5400000000000000000000)*(1-(t0^2 * t1^3)) +
    ((40901027497561 : ℝ) / 5400000000000000000000)*(1-(t0^2 * t1^2 * t2^1)) +
    ((34832528253160561 : ℝ) / 27000000000000000000000)*(1-(t0^2 * t1^2)) +
    ((40901027497561 : ℝ) / 5400000000000000000000)*(1-(t0^2 * t1^1 * t2^2)) +
    ((34832528253160561 : ℝ) / 27000000000000000000000)*(1-(t0^2 * t1^1 * t2^1)) +
    ((1677957117883739 : ℝ) / 45000000000000000000)*(1-(t0^2 * t1^1)) +
    ((40901027497561 : ℝ) / 5400000000000000000000)*(1-(t0^2 * t2^3)) +
    ((34832528253160561 : ℝ) / 27000000000000000000000)*(1-(t0^2 * t2^2)) +
    ((1677957117883739 : ℝ) / 45000000000000000000)*(1-(t0^2 * t2^1)) +
    ((35066447634263 : ℝ) / 67500000000000000)*(t0^2) +
    ((6463621960706141 : ℝ) / 5400000000000000000000)*(t0^1 * t1^3) +
    ((6463621960706141 : ℝ) / 5400000000000000000000)*(t0^1 * t1^2 * t2^1) +
    ((3248442915642471547 : ℝ) / 13500000000000000000000)*(t0^1 * t1^2) +
    ((6463621960706141 : ℝ) / 5400000000000000000000)*(t0^1 * t1^1 * t2^2) +
    ((3248442915642471547 : ℝ) / 13500000000000000000000)*(t0^1 * t1^1 * t2^1) +
    ((283599362667597053 : ℝ) / 22500000000000000000)*(t0^1 * t1^1) +
    ((6463621960706141 : ℝ) / 5400000000000000000000)*(t0^1 * t2^3) +
    ((3248442915642471547 : ℝ) / 13500000000000000000000)*(t0^1 * t2^2) +
    ((283599362667597053 : ℝ) / 22500000000000000000)*(t0^1 * t2^1) +
    ((6214135136282449 : ℝ) / 33750000000000000)*(t0^1) +
    ((6108625526604293 : ℝ) / 5400000000000000000000)*(t1^3) +
    ((6108625526604293 : ℝ) / 5400000000000000000000)*(t1^2 * t2^1) +
    ((229772074629573707 : ℝ) / 54000000000000000000000)*(1-(t1^2)) +
    ((6108625526604293 : ℝ) / 5400000000000000000000)*(t1^1 * t2^2) +
    ((229772074629573707 : ℝ) / 54000000000000000000000)*(1-(t1^1 * t2^1)) +
    ((206539128635155393 : ℝ) / 90000000000000000000)*(1-(t1^1)) +
    ((6108625526604293 : ℝ) / 5400000000000000000000)*(t2^3) +
    ((229772074629573707 : ℝ) / 54000000000000000000000)*(1-(t2^2)) +
    ((206539128635155393 : ℝ) / 90000000000000000000)*(1-(t2^1))) := by
    calc
      J a c d = J (((3359 : ℝ) / 10000)+((61 : ℝ) / 10000)*t0) (((1 : ℝ) / 3)+((77 : ℝ) / 3000)*t1) (((1 : ℝ) / 3)+((77 : ℝ) / 3000)*t2) := by
        rw [hxt0,hxt1,hxt2]
      _ = _ := h
  rw [hh]
  positivity


 theorem K_pos (a b c : ℝ)
    (hal : ((3359 : ℝ) / 10000) ≤ a) (hau : a ≤ ((171 : ℝ) / 500))
    (hbl : ((3359 : ℝ) / 10000) ≤ b) (hbu : b ≤ ((171 : ℝ) / 500))
    (hcl : ((35843 : ℝ) / 100000) ≤ c) (hcu : c ≤ ((8961 : ℝ) / 25000))
    : 0 < K a b c := by
  let t0 : ℝ := (a-((3359 : ℝ) / 10000))/((61 : ℝ) / 10000)
  have ht0l : 0 ≤ t0 := by dsimp [t0]; exact div_nonneg (sub_nonneg.mpr hal) (by norm_num)
  have ht0u : t0 ≤ 1 := by
    dsimp [t0]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < ((61 : ℝ) / 10000))).mpr
    linarith
  have hxt0 : a = ((3359 : ℝ) / 10000)+((61 : ℝ) / 10000)*t0 := by dsimp [t0]; ring
  let t1 : ℝ := (b-((3359 : ℝ) / 10000))/((61 : ℝ) / 10000)
  have ht1l : 0 ≤ t1 := by dsimp [t1]; exact div_nonneg (sub_nonneg.mpr hbl) (by norm_num)
  have ht1u : t1 ≤ 1 := by
    dsimp [t1]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < ((61 : ℝ) / 10000))).mpr
    linarith
  have hxt1 : b = ((3359 : ℝ) / 10000)+((61 : ℝ) / 10000)*t1 := by dsimp [t1]; ring
  let t2 : ℝ := (c-((35843 : ℝ) / 100000))/((1 : ℝ) / 100000)
  have ht2l : 0 ≤ t2 := by dsimp [t2]; exact div_nonneg (sub_nonneg.mpr hcl) (by norm_num)
  have ht2u : t2 ≤ 1 := by
    dsimp [t2]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < ((1 : ℝ) / 100000))).mpr
    linarith
  have hxt2 : c = ((35843 : ℝ) / 100000)+((1 : ℝ) / 100000)*t2 := by dsimp [t2]; ring
  have hm0 : 0 ≤ 1-(t0^3 * t2^3) := sub_nonneg.mpr (cert_mul_le_one (show t0^3 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht2l 3) (show t2^3 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm1 : 0 ≤ 1-(t0^3 * t2^2) := sub_nonneg.mpr (cert_mul_le_one (show t0^3 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht2l 2) (show t2^2 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm2 : 0 ≤ 1-(t0^3 * t2^1) := sub_nonneg.mpr (cert_mul_le_one (show t0^3 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht2l 1) (show t2^1 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm3 : 0 ≤ 1-(t0^3) := sub_nonneg.mpr (show t0^3 ≤ 1 from pow_le_one₀ ht0l ht0u)
  have hm4 : 0 ≤ 1-(t0^2 * t1^1 * t2^3) := sub_nonneg.mpr (cert_mul_le_one (cert_mul_le_one (show t0^2 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 1) (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u)) (pow_nonneg ht2l 3) (show t2^3 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm5 : 0 ≤ 1-(t0^2 * t1^1 * t2^2) := sub_nonneg.mpr (cert_mul_le_one (cert_mul_le_one (show t0^2 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 1) (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u)) (pow_nonneg ht2l 2) (show t2^2 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm6 : 0 ≤ 1-(t0^2 * t1^1 * t2^1) := sub_nonneg.mpr (cert_mul_le_one (cert_mul_le_one (show t0^2 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 1) (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u)) (pow_nonneg ht2l 1) (show t2^1 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm7 : 0 ≤ 1-(t0^2 * t1^1) := sub_nonneg.mpr (cert_mul_le_one (show t0^2 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 1) (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u))
  have hm8 : 0 ≤ 1-(t0^2 * t2^4) := sub_nonneg.mpr (cert_mul_le_one (show t0^2 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht2l 4) (show t2^4 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm9 : 0 ≤ 1-(t0^2 * t2^3) := sub_nonneg.mpr (cert_mul_le_one (show t0^2 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht2l 3) (show t2^3 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm10 : 0 ≤ 1-(t0^2 * t2^2) := sub_nonneg.mpr (cert_mul_le_one (show t0^2 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht2l 2) (show t2^2 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm11 : 0 ≤ 1-(t0^2 * t2^1) := sub_nonneg.mpr (cert_mul_le_one (show t0^2 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht2l 1) (show t2^1 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm13 : 0 ≤ 1-(t0^1 * t1^2 * t2^3) := sub_nonneg.mpr (cert_mul_le_one (cert_mul_le_one (show t0^1 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 2) (show t1^2 ≤ 1 from pow_le_one₀ ht1l ht1u)) (pow_nonneg ht2l 3) (show t2^3 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm14 : 0 ≤ 1-(t0^1 * t1^2 * t2^2) := sub_nonneg.mpr (cert_mul_le_one (cert_mul_le_one (show t0^1 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 2) (show t1^2 ≤ 1 from pow_le_one₀ ht1l ht1u)) (pow_nonneg ht2l 2) (show t2^2 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm15 : 0 ≤ 1-(t0^1 * t1^2 * t2^1) := sub_nonneg.mpr (cert_mul_le_one (cert_mul_le_one (show t0^1 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 2) (show t1^2 ≤ 1 from pow_le_one₀ ht1l ht1u)) (pow_nonneg ht2l 1) (show t2^1 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm16 : 0 ≤ 1-(t0^1 * t1^2) := sub_nonneg.mpr (cert_mul_le_one (show t0^1 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 2) (show t1^2 ≤ 1 from pow_le_one₀ ht1l ht1u))
  have hm17 : 0 ≤ 1-(t0^1 * t1^1 * t2^4) := sub_nonneg.mpr (cert_mul_le_one (cert_mul_le_one (show t0^1 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 1) (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u)) (pow_nonneg ht2l 4) (show t2^4 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm18 : 0 ≤ 1-(t0^1 * t1^1 * t2^3) := sub_nonneg.mpr (cert_mul_le_one (cert_mul_le_one (show t0^1 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 1) (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u)) (pow_nonneg ht2l 3) (show t2^3 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm19 : 0 ≤ 1-(t0^1 * t1^1 * t2^2) := sub_nonneg.mpr (cert_mul_le_one (cert_mul_le_one (show t0^1 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 1) (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u)) (pow_nonneg ht2l 2) (show t2^2 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm20 : 0 ≤ 1-(t0^1 * t1^1 * t2^1) := sub_nonneg.mpr (cert_mul_le_one (cert_mul_le_one (show t0^1 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht1l 1) (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u)) (pow_nonneg ht2l 1) (show t2^1 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm22 : 0 ≤ 1-(t0^1 * t2^4) := sub_nonneg.mpr (cert_mul_le_one (show t0^1 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht2l 4) (show t2^4 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm23 : 0 ≤ 1-(t0^1 * t2^3) := sub_nonneg.mpr (cert_mul_le_one (show t0^1 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht2l 3) (show t2^3 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm24 : 0 ≤ 1-(t0^1 * t2^2) := sub_nonneg.mpr (cert_mul_le_one (show t0^1 ≤ 1 from pow_le_one₀ ht0l ht0u) (pow_nonneg ht2l 2) (show t2^2 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm26 : 0 ≤ 1-(t0^1) := sub_nonneg.mpr (show t0^1 ≤ 1 from pow_le_one₀ ht0l ht0u)
  have hm27 : 0 ≤ 1-(t1^3 * t2^3) := sub_nonneg.mpr (cert_mul_le_one (show t1^3 ≤ 1 from pow_le_one₀ ht1l ht1u) (pow_nonneg ht2l 3) (show t2^3 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm28 : 0 ≤ 1-(t1^3 * t2^2) := sub_nonneg.mpr (cert_mul_le_one (show t1^3 ≤ 1 from pow_le_one₀ ht1l ht1u) (pow_nonneg ht2l 2) (show t2^2 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm29 : 0 ≤ 1-(t1^3 * t2^1) := sub_nonneg.mpr (cert_mul_le_one (show t1^3 ≤ 1 from pow_le_one₀ ht1l ht1u) (pow_nonneg ht2l 1) (show t2^1 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm30 : 0 ≤ 1-(t1^3) := sub_nonneg.mpr (show t1^3 ≤ 1 from pow_le_one₀ ht1l ht1u)
  have hm31 : 0 ≤ 1-(t1^2 * t2^4) := sub_nonneg.mpr (cert_mul_le_one (show t1^2 ≤ 1 from pow_le_one₀ ht1l ht1u) (pow_nonneg ht2l 4) (show t2^4 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm32 : 0 ≤ 1-(t1^2 * t2^3) := sub_nonneg.mpr (cert_mul_le_one (show t1^2 ≤ 1 from pow_le_one₀ ht1l ht1u) (pow_nonneg ht2l 3) (show t2^3 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm33 : 0 ≤ 1-(t1^2 * t2^2) := sub_nonneg.mpr (cert_mul_le_one (show t1^2 ≤ 1 from pow_le_one₀ ht1l ht1u) (pow_nonneg ht2l 2) (show t2^2 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm34 : 0 ≤ 1-(t1^2 * t2^1) := sub_nonneg.mpr (cert_mul_le_one (show t1^2 ≤ 1 from pow_le_one₀ ht1l ht1u) (pow_nonneg ht2l 1) (show t2^1 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm36 : 0 ≤ 1-(t1^1 * t2^4) := sub_nonneg.mpr (cert_mul_le_one (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u) (pow_nonneg ht2l 4) (show t2^4 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm37 : 0 ≤ 1-(t1^1 * t2^3) := sub_nonneg.mpr (cert_mul_le_one (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u) (pow_nonneg ht2l 3) (show t2^3 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm38 : 0 ≤ 1-(t1^1 * t2^2) := sub_nonneg.mpr (cert_mul_le_one (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u) (pow_nonneg ht2l 2) (show t2^2 ≤ 1 from pow_le_one₀ ht2l ht2u))
  have hm40 : 0 ≤ 1-(t1^1) := sub_nonneg.mpr (show t1^1 ≤ 1 from pow_le_one₀ ht1l ht1u)
  have h : K (((3359 : ℝ) / 10000)+((61 : ℝ) / 10000)*t0) (((3359 : ℝ) / 10000)+((61 : ℝ) / 10000)*t1) (((35843 : ℝ) / 100000)+((1 : ℝ) / 100000)*t2) = ((344031080050691113789877 : ℝ) / 10000000000000000000000000) + (
    ((226981 : ℝ) / 200000000000000000000000000)*(1-(t0^3 * t2^3)) +
    ((106120199949 : ℝ) / 200000000000000000000000000)*(1-(t0^3 * t2^2)) +
    ((9910245120652007 : ℝ) / 200000000000000000000000000)*(1-(t0^3 * t2^1)) +
    ((2349179776856908967 : ℝ) / 200000000000000000000000000)*(1-(t0^3)) +
    ((226981 : ℝ) / 200000000000000000000000000)*(1-(t0^2 * t1^1 * t2^3)) +
    ((106120199949 : ℝ) / 200000000000000000000000000)*(1-(t0^2 * t1^1 * t2^2)) +
    ((9910245120652007 : ℝ) / 200000000000000000000000000)*(1-(t0^2 * t1^1 * t2^1)) +
    ((2349179776856908967 : ℝ) / 200000000000000000000000000)*(1-(t0^2 * t1^1)) +
    ((3721 : ℝ) / 2000000000000000000000000000)*(1-(t0^2 * t2^4)) +
    ((723485193 : ℝ) / 500000000000000000000000000)*(1-(t0^2 * t2^3)) +
    ((354034582831407 : ℝ) / 1000000000000000000000000000)*(1-(t0^2 * t2^2)) +
    ((12566615421656030477 : ℝ) / 500000000000000000000000000)*(1-(t0^2 * t2^1)) +
    ((1744503258206325700159 : ℝ) / 2000000000000000000000000000)*(t0^2) +
    ((226981 : ℝ) / 200000000000000000000000000)*(1-(t0^1 * t1^2 * t2^3)) +
    ((106120199949 : ℝ) / 200000000000000000000000000)*(1-(t0^1 * t1^2 * t2^2)) +
    ((9910245120652007 : ℝ) / 200000000000000000000000000)*(1-(t0^1 * t1^2 * t2^1)) +
    ((2349179776856908967 : ℝ) / 200000000000000000000000000)*(1-(t0^1 * t1^2)) +
    ((3721 : ℝ) / 2000000000000000000000000000)*(1-(t0^1 * t1^1 * t2^4)) +
    ((723485193 : ℝ) / 500000000000000000000000000)*(1-(t0^1 * t1^1 * t2^3)) +
    ((354034582831407 : ℝ) / 1000000000000000000000000000)*(1-(t0^1 * t1^1 * t2^2)) +
    ((12566615421656030477 : ℝ) / 500000000000000000000000000)*(1-(t0^1 * t1^1 * t2^1)) +
    ((1744503258206325700159 : ℝ) / 2000000000000000000000000000)*(t0^1 * t1^1) +
    ((1468697 : ℝ) / 2000000000000000000000000000)*(1-(t0^1 * t2^4)) +
    ((82101733843 : ℝ) / 250000000000000000000000000)*(1-(t0^1 * t2^3)) +
    ((26260836267342729 : ℝ) / 1000000000000000000000000000)*(1-(t0^1 * t2^2)) +
    ((90748895393394506129 : ℝ) / 125000000000000000000000000)*(t0^1 * t2^1) +
    ((549025114405517904842317 : ℝ) / 2000000000000000000000000000)*(1-(t0^1)) +
    ((226981 : ℝ) / 200000000000000000000000000)*(1-(t1^3 * t2^3)) +
    ((106120199949 : ℝ) / 200000000000000000000000000)*(1-(t1^3 * t2^2)) +
    ((9910245120652007 : ℝ) / 200000000000000000000000000)*(1-(t1^3 * t2^1)) +
    ((2349179776856908967 : ℝ) / 200000000000000000000000000)*(1-(t1^3)) +
    ((3721 : ℝ) / 2000000000000000000000000000)*(1-(t1^2 * t2^4)) +
    ((723485193 : ℝ) / 500000000000000000000000000)*(1-(t1^2 * t2^3)) +
    ((354034582831407 : ℝ) / 1000000000000000000000000000)*(1-(t1^2 * t2^2)) +
    ((12566615421656030477 : ℝ) / 500000000000000000000000000)*(1-(t1^2 * t2^1)) +
    ((1744503258206325700159 : ℝ) / 2000000000000000000000000000)*(t1^2) +
    ((1468697 : ℝ) / 2000000000000000000000000000)*(1-(t1^1 * t2^4)) +
    ((82101733843 : ℝ) / 250000000000000000000000000)*(1-(t1^1 * t2^3)) +
    ((26260836267342729 : ℝ) / 1000000000000000000000000000)*(1-(t1^1 * t2^2)) +
    ((90748895393394506129 : ℝ) / 125000000000000000000000000)*(t1^1 * t2^1) +
    ((549025114405517904842317 : ℝ) / 2000000000000000000000000000)*(1-(t1^1)) +
    ((232099357 : ℝ) / 2000000000000000000000000000)*(t2^4) +
    ((30521864905161 : ℝ) / 500000000000000000000000000)*(t2^3) +
    ((8505723273692746259 : ℝ) / 1000000000000000000000000000)*(t2^2) +
    ((171693580221694099938069 : ℝ) / 500000000000000000000000000)*(t2^1)) := by
    unfold K
    ring
  have hh : K a b c = ((344031080050691113789877 : ℝ) / 10000000000000000000000000) + (
    ((226981 : ℝ) / 200000000000000000000000000)*(1-(t0^3 * t2^3)) +
    ((106120199949 : ℝ) / 200000000000000000000000000)*(1-(t0^3 * t2^2)) +
    ((9910245120652007 : ℝ) / 200000000000000000000000000)*(1-(t0^3 * t2^1)) +
    ((2349179776856908967 : ℝ) / 200000000000000000000000000)*(1-(t0^3)) +
    ((226981 : ℝ) / 200000000000000000000000000)*(1-(t0^2 * t1^1 * t2^3)) +
    ((106120199949 : ℝ) / 200000000000000000000000000)*(1-(t0^2 * t1^1 * t2^2)) +
    ((9910245120652007 : ℝ) / 200000000000000000000000000)*(1-(t0^2 * t1^1 * t2^1)) +
    ((2349179776856908967 : ℝ) / 200000000000000000000000000)*(1-(t0^2 * t1^1)) +
    ((3721 : ℝ) / 2000000000000000000000000000)*(1-(t0^2 * t2^4)) +
    ((723485193 : ℝ) / 500000000000000000000000000)*(1-(t0^2 * t2^3)) +
    ((354034582831407 : ℝ) / 1000000000000000000000000000)*(1-(t0^2 * t2^2)) +
    ((12566615421656030477 : ℝ) / 500000000000000000000000000)*(1-(t0^2 * t2^1)) +
    ((1744503258206325700159 : ℝ) / 2000000000000000000000000000)*(t0^2) +
    ((226981 : ℝ) / 200000000000000000000000000)*(1-(t0^1 * t1^2 * t2^3)) +
    ((106120199949 : ℝ) / 200000000000000000000000000)*(1-(t0^1 * t1^2 * t2^2)) +
    ((9910245120652007 : ℝ) / 200000000000000000000000000)*(1-(t0^1 * t1^2 * t2^1)) +
    ((2349179776856908967 : ℝ) / 200000000000000000000000000)*(1-(t0^1 * t1^2)) +
    ((3721 : ℝ) / 2000000000000000000000000000)*(1-(t0^1 * t1^1 * t2^4)) +
    ((723485193 : ℝ) / 500000000000000000000000000)*(1-(t0^1 * t1^1 * t2^3)) +
    ((354034582831407 : ℝ) / 1000000000000000000000000000)*(1-(t0^1 * t1^1 * t2^2)) +
    ((12566615421656030477 : ℝ) / 500000000000000000000000000)*(1-(t0^1 * t1^1 * t2^1)) +
    ((1744503258206325700159 : ℝ) / 2000000000000000000000000000)*(t0^1 * t1^1) +
    ((1468697 : ℝ) / 2000000000000000000000000000)*(1-(t0^1 * t2^4)) +
    ((82101733843 : ℝ) / 250000000000000000000000000)*(1-(t0^1 * t2^3)) +
    ((26260836267342729 : ℝ) / 1000000000000000000000000000)*(1-(t0^1 * t2^2)) +
    ((90748895393394506129 : ℝ) / 125000000000000000000000000)*(t0^1 * t2^1) +
    ((549025114405517904842317 : ℝ) / 2000000000000000000000000000)*(1-(t0^1)) +
    ((226981 : ℝ) / 200000000000000000000000000)*(1-(t1^3 * t2^3)) +
    ((106120199949 : ℝ) / 200000000000000000000000000)*(1-(t1^3 * t2^2)) +
    ((9910245120652007 : ℝ) / 200000000000000000000000000)*(1-(t1^3 * t2^1)) +
    ((2349179776856908967 : ℝ) / 200000000000000000000000000)*(1-(t1^3)) +
    ((3721 : ℝ) / 2000000000000000000000000000)*(1-(t1^2 * t2^4)) +
    ((723485193 : ℝ) / 500000000000000000000000000)*(1-(t1^2 * t2^3)) +
    ((354034582831407 : ℝ) / 1000000000000000000000000000)*(1-(t1^2 * t2^2)) +
    ((12566615421656030477 : ℝ) / 500000000000000000000000000)*(1-(t1^2 * t2^1)) +
    ((1744503258206325700159 : ℝ) / 2000000000000000000000000000)*(t1^2) +
    ((1468697 : ℝ) / 2000000000000000000000000000)*(1-(t1^1 * t2^4)) +
    ((82101733843 : ℝ) / 250000000000000000000000000)*(1-(t1^1 * t2^3)) +
    ((26260836267342729 : ℝ) / 1000000000000000000000000000)*(1-(t1^1 * t2^2)) +
    ((90748895393394506129 : ℝ) / 125000000000000000000000000)*(t1^1 * t2^1) +
    ((549025114405517904842317 : ℝ) / 2000000000000000000000000000)*(1-(t1^1)) +
    ((232099357 : ℝ) / 2000000000000000000000000000)*(t2^4) +
    ((30521864905161 : ℝ) / 500000000000000000000000000)*(t2^3) +
    ((8505723273692746259 : ℝ) / 1000000000000000000000000000)*(t2^2) +
    ((171693580221694099938069 : ℝ) / 500000000000000000000000000)*(t2^1)) := by
    calc
      K a b c = K (((3359 : ℝ) / 10000)+((61 : ℝ) / 10000)*t0) (((3359 : ℝ) / 10000)+((61 : ℝ) / 10000)*t1) (((35843 : ℝ) / 100000)+((1 : ℝ) / 100000)*t2) := by
        rw [hxt0,hxt1,hxt2]
      _ = _ := h
  rw [hh]
  positivity


 theorem L_pos (a b : ℝ)
    (hal : ((1 : ℝ) / 3) ≤ a) (hau : a ≤ ((10 : ℝ) / 29))
    (hbl : ((1 : ℝ) / 3) ≤ b) (hbu : b ≤ ((10 : ℝ) / 29))
    : 0 < L a b := by
  let t0 : ℝ := (a-((1 : ℝ) / 3))/((1 : ℝ) / 87)
  have ht0l : 0 ≤ t0 := by dsimp [t0]; exact div_nonneg (sub_nonneg.mpr hal) (by norm_num)
  have ht0u : t0 ≤ 1 := by
    dsimp [t0]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < ((1 : ℝ) / 87))).mpr
    linarith
  have hxt0 : a = ((1 : ℝ) / 3)+((1 : ℝ) / 87)*t0 := by dsimp [t0]; ring
  let t1 : ℝ := (b-((1 : ℝ) / 3))/((1 : ℝ) / 87)
  have ht1l : 0 ≤ t1 := by dsimp [t1]; exact div_nonneg (sub_nonneg.mpr hbl) (by norm_num)
  have ht1u : t1 ≤ 1 := by
    dsimp [t1]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < ((1 : ℝ) / 87))).mpr
    linarith
  have hxt1 : b = ((1 : ℝ) / 3)+((1 : ℝ) / 87)*t1 := by dsimp [t1]; ring
  have h : L (((1 : ℝ) / 3)+((1 : ℝ) / 87)*t0) (((1 : ℝ) / 3)+((1 : ℝ) / 87)*t1) = ((85 : ℝ) / 27) + (
    ((1 : ℝ) / 658503)*(t0^3) +
    ((1 : ℝ) / 658503)*(t0^2 * t1^1) +
    ((10 : ℝ) / 22707)*(t0^2) +
    ((1 : ℝ) / 658503)*(t0^1 * t1^2) +
    ((10 : ℝ) / 22707)*(t0^1 * t1^1) +
    ((5 : ℝ) / 261)*(t0^1) +
    ((1 : ℝ) / 658503)*(t1^3) +
    ((10 : ℝ) / 22707)*(t1^2) +
    ((5 : ℝ) / 261)*(t1^1)) := by
    unfold L
    ring
  have hh : L a b = ((85 : ℝ) / 27) + (
    ((1 : ℝ) / 658503)*(t0^3) +
    ((1 : ℝ) / 658503)*(t0^2 * t1^1) +
    ((10 : ℝ) / 22707)*(t0^2) +
    ((1 : ℝ) / 658503)*(t0^1 * t1^2) +
    ((10 : ℝ) / 22707)*(t0^1 * t1^1) +
    ((5 : ℝ) / 261)*(t0^1) +
    ((1 : ℝ) / 658503)*(t1^3) +
    ((10 : ℝ) / 22707)*(t1^2) +
    ((5 : ℝ) / 261)*(t1^1)) := by
    calc
      L a b = L (((1 : ℝ) / 3)+((1 : ℝ) / 87)*t0) (((1 : ℝ) / 3)+((1 : ℝ) / 87)*t1) := by
        rw [hxt0,hxt1]
      _ = _ := h
  rw [hh]
  positivity


theorem N_zero (a c : ℝ) (ha : V a = 0) (hc : W c = 0) (hap : 0 < a) (hcp : 0 < c) : N a c = 0 := by
  have h : (1+a*c)*N a c = (5 * a * c ^ 4 + 18 * a * c ^ 3 + 7 * a * c ^ 2 - 5 * a * c + 5 * c ^ 5 + 15 * c ^ 4 + 2 * c ^ 3 + 8 * c ^ 2 + 10 * c - 5) * V a + (-3 * a ^ 3 * c - 3 * a ^ 3 - 13 * a ^ 2 * c - 13 * a ^ 2 - 10 * a * c - 10 * a + 5 * c + 5) * W c := by
    unfold N V W
    ring
  rw [ha,hc,mul_zero,mul_zero,add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)
theorem J_ident (a c d : ℝ) : N a c - N a d = (d-c)*J a c d := by
  unfold N J
  ring
theorem K_ident (a b c : ℝ) : N a c - N b c = (b-a)*K a b c := by
  unfold N K
  ring
theorem L_ident (a b : ℝ) : V b - V a = (b-a)*L a b := by
  unfold V L
  ring

end SchurPisot
