module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
noncomputable section

open scoped BigOperators
namespace AllPartialPR
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 3000000

def bias (q:ℝ) := (1-q^2)/(1+q^2)
def trans (q:ℝ) := 2*q/(1+q^2)
def loss (q:ℝ) := (1-bias q)/2

theorem bias_pos {q:ℝ} (hq:0<q) (h1:q<1) : 0<bias q := by
  unfold bias
  apply div_pos _ (by positivity)
  nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+q by linarith)]

theorem bias_lt_one {q:ℝ} (hq:0<q) : bias q<1 := by
  unfold bias
  apply (div_lt_iff₀ (by positivity : 0<1+q^2)).2
  nlinarith

theorem trans_pos {q:ℝ} (hq:0<q) : 0<trans q := by
  unfold trans
  positivity

theorem trans_le_one (q:ℝ) : trans q≤1 := by
  unfold trans
  apply (div_le_iff₀ (by positivity : 0<1+q^2)).2
  nlinarith [sq_nonneg (q-1)]

theorem loss_pos {q:ℝ} (hq:0<q) : 0<loss q := by
  unfold loss
  linarith [bias_lt_one hq]

theorem loss_exact (q:ℝ) : loss q = q^2/(1+q^2) := by
  unfold loss bias
  field_simp
  ring

def hLat (z:ℝ) := (1-z^2)/(1+z^2)
def uLat (z:ℝ) := 2*z/(1+z^2)

theorem lat_unit (z:ℝ) : hLat z^2+uLat z^2=1 := by
  unfold hLat uLat
  field_simp
  ring

theorem hLat_bounds (z:ℝ) : -1≤hLat z ∧ hLat z≤1 := by
  unfold hLat
  constructor
  · apply (le_div_iff₀ (by positivity : 0<1+z^2)).2
    nlinarith [sq_nonneg z]
  · apply (div_le_iff₀ (by positivity : 0<1+z^2)).2
    nlinarith [sq_nonneg z]

theorem uLat_pos {z:ℝ} (hz:0<z) : 0<uLat z := by
  unfold uLat
  positivity

theorem hLat_inv {z:ℝ} (hz:z≠0) : hLat z⁻¹ = -hLat z := by
  unfold hLat
  field_simp [hz] <;> ring

theorem uLat_inv {z:ℝ} (hz:z≠0) : uLat z⁻¹ = uLat z := by
  unfold uLat
  field_simp [hz] <;> ring

theorem hardy_zero_scalar (q z:ℝ) :
    1+bias q*(hLat z-hLat (z*q))-hLat z*hLat (z*q)-
      trans q*uLat z*uLat (z*q)=0 := by
  unfold bias trans hLat uLat
  field_simp
  ring

/-- Exact relation avoids an infinite geometric-series estimate. -/
theorem hardy_tel_scalar (q z:ℝ) :
    bias q*(uLat z*uLat (z*q)) = trans q*(hLat (z*q)-hLat z) := by
  unfold bias trans hLat uLat
  field_simp
  ring

def Q (q:ℝ)(N r:ℕ) := q^((r:ℤ)-(N:ℤ))
def height (q:ℝ)(N r:ℕ) := hLat (Q q N r)
def radius (q:ℝ)(N r:ℕ) := uLat (Q q N r)

theorem Q_pos {q:ℝ} (hq:0<q) (N r:ℕ) : 0<Q q N r := by
  unfold Q
  exact zpow_pos hq _

theorem Q_next {q:ℝ} (hq:q≠0) (N r:ℕ) : Q q N (r+1)=Q q N r*q := by
  unfold Q
  have he : ((r+1:ℕ):ℤ)-(N:ℤ)=((r:ℤ)-(N:ℤ))+1 := by omega
  rw [he,zpow_add_one₀ hq]

theorem Q_mirror (q:ℝ) (N r:ℕ) (hr:r≤2*N) :
    Q q N (2*N-r)=(Q q N r)⁻¹ := by
  unfold Q
  have he : ((2*N-r:ℕ):ℤ)-(N:ℤ)=-((r:ℤ)-(N:ℤ)) := by omega
  rw [he,zpow_neg]

theorem height_mirror {q:ℝ} (hq:0<q) (N r:ℕ) (hr:r≤2*N) :
    height q N (2*N-r) = -height q N r := by
  unfold height
  rw [Q_mirror q N r hr,hLat_inv (ne_of_gt (Q_pos hq N r))]

theorem radius_mirror {q:ℝ} (hq:0<q) (N r:ℕ) (hr:r≤2*N) :
    radius q N (2*N-r) = radius q N r := by
  unfold radius
  rw [Q_mirror q N r hr,uLat_inv (ne_of_gt (Q_pos hq N r))]

theorem height_radius_unit (q:ℝ) (N r:ℕ) :
    height q N r^2+radius q N r^2=1 := lat_unit _

theorem radius_pos {q:ℝ} (hq:0<q) (N r:ℕ) : 0<radius q N r :=
  uLat_pos (Q_pos hq N r)

theorem height_bounds (q:ℝ)(N r:ℕ) : -1≤height q N r ∧ height q N r≤1 :=
  hLat_bounds _

theorem hardy_zero {q:ℝ} (hq:0<q) (N r:ℕ) :
    1+bias q*(height q N r-height q N (r+1))-
      height q N r*height q N (r+1)-
      trans q*radius q N r*radius q N (r+1)=0 := by
  unfold height radius
  rw [Q_next (ne_of_gt hq)]
  exact hardy_zero_scalar q (Q q N r)

theorem hardy_tel {q:ℝ} (hq:0<q) (N r:ℕ) :
    bias q*(radius q N r*radius q N (r+1)) =
      trans q*(height q N (r+1)-height q N r) := by
  unfold height radius
  rw [Q_next (ne_of_gt hq)]
  exact hardy_tel_scalar q (Q q N r)

def latSum (q:ℝ)(N:ℕ) := ∑ r∈Finset.range (2*N), radius q N r*radius q N (r+1)

theorem latSum_nonneg {q:ℝ} (hq:0<q) (N:ℕ) : 0≤latSum q N := by
  unfold latSum
  apply Finset.sum_nonneg
  intro r hr
  exact mul_nonneg (radius_pos hq N r).le (radius_pos hq N (r+1)).le

theorem latSum_tel {q:ℝ} (hq:0<q) (N:ℕ) :
    bias q*latSum q N = trans q*(height q N (2*N)-height q N 0) := by
  unfold latSum
  rw [Finset.mul_sum]
  calc
    _ = ∑ r∈Finset.range (2*N), trans q*(height q N (r+1)-height q N r) := by
      apply Finset.sum_congr rfl
      intro r hr
      exact hardy_tel hq N r
    _ = _ := by rw [←Finset.mul_sum,Finset.sum_range_sub]

theorem latSum_bound {q:ℝ} (hq:0<q) (h1:q<1) (N:ℕ) :
    latSum q N≤2/bias q := by
  have hb := bias_pos hq h1
  have ht := trans_pos hq
  have ht1 := trans_le_one q
  have hhN := height_bounds q N (2*N)
  have hh0 := height_bounds q N 0
  have htel:=latSum_tel hq N
  apply (le_div_iff₀ hb).2
  calc
    latSum q N*bias q = trans q*(height q N (2*N)-height q N 0) := by linarith
    _ ≤ trans q*2 := mul_le_mul_of_nonneg_left (by linarith) ht.le
    _ ≤ 2 := by linarith

theorem tail_bound (q:ℝ) (N:ℕ) : 1-height q N (2*N)≤2*(q^2)^N := by
  have he : ((2*N:ℕ):ℤ)-(N:ℤ)=(N:ℤ) := by omega
  unfold height Q hLat
  rw [he,zpow_natCast]
  have hden : 0<1+(q^N)^2 := by positivity
  have hid : 1-(1-(q^N)^2)/(1+(q^N)^2)=2*(q^N)^2/(1+(q^N)^2) := by
    field_simp
    ring
  rw [hid]
  calc
    _ ≤ 2*(q^N)^2 := by
      apply (div_le_iff₀ hden).2
      nlinarith [sq_nonneg ((q^N)^2)]
    _ = 2*(q^2)^N := by
      rw [←pow_mul q N 2,←pow_mul q 2 N,Nat.mul_comm N 2]

#print axioms latSum_bound
end AllPartialPR
