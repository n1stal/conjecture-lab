module
public import ReddyBase
public import Mathlib.Data.Nat.Find

@[expose] public section
noncomputable section
namespace ErdosReddy1976
open Filter Finset
open scoped BigOperators Topology

/-- Gap multiplier, tending to infinity. -/
def gapHeight (j : ℕ) : ℕ := (j+2)^2

/-- Explicit dyadic variant of the audited dense-band schedule. -/
def cutoff : ℕ → ℕ
  | 0 => 1
  | j+1 => 2^(4*gapHeight j+10) * (gapHeight j*cutoff j)

def midpoint (j : ℕ) : ℕ := gapHeight j*cutoff j

def bandScale (j : ℕ) : ℝ := (2:ℝ)^(gapHeight j+2)

def gapRadius (j : ℕ) : ℝ := (2:ℝ)^(gapHeight j)*(midpoint j:ℝ)

theorem cutoff_zero : cutoff 0 = 1 := rfl

theorem cutoff_succ (j : ℕ) :
    cutoff (j+1)=2^(4*gapHeight j+10)*midpoint j := rfl

theorem gapHeight_ge_four (j : ℕ) : 4≤gapHeight j := by
  unfold gapHeight
  have h : (2:ℕ)≤j+2 := by omega
  exact Nat.pow_le_pow_left h 2

theorem cutoff_pos (j : ℕ) : 0<cutoff j := by
  induction j with
  | zero => norm_num [cutoff]
  | succ j ih =>
    rw [cutoff_succ]
    unfold midpoint
    have h := gapHeight_ge_four j
    positivity

theorem midpoint_pos (j : ℕ) : 0<midpoint j := by
  unfold midpoint
  have h := gapHeight_ge_four j
  have hd := cutoff_pos j
  positivity

theorem cutoff_lt_midpoint (j : ℕ) : cutoff j<midpoint j := by
  unfold midpoint
  have h := gapHeight_ge_four j
  have hd := cutoff_pos j
  have hh := Nat.mul_le_mul_right (cutoff j) h
  omega

theorem midpoint_mul64_le_cutoff (j : ℕ) : 64*midpoint j≤cutoff (j+1) := by
  rw [cutoff_succ]
  apply Nat.mul_le_mul_right
  calc
    64 = (2:ℕ)^6 := by norm_num
    _ ≤ 2^(4*gapHeight j+10) := Nat.pow_le_pow_right (by omega) (by omega)

theorem midpoint_lt_cutoff (j : ℕ) : midpoint j<cutoff (j+1) := by
  have h := midpoint_mul64_le_cutoff j
  have hp := midpoint_pos j
  omega

theorem cutoff_strictMono : StrictMono cutoff :=
  strictMono_nat_of_lt_succ (fun j=>(cutoff_lt_midpoint j).trans (midpoint_lt_cutoff j))

theorem cutoff_ge_succ (j : ℕ) : j+1≤cutoff j := by
  induction j with
  | zero => norm_num [cutoff]
  | succ j ih =>
    have h := cutoff_strictMono (Nat.lt_succ_self j)
    simp only [Nat.succ_eq_add_one] at h ⊢
    omega

theorem cutoff_tendsto : Tendsto cutoff atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop b] with j hj
  exact hj.trans (by have h:=cutoff_ge_succ j; omega)

theorem bandScale_ge_one (j : ℕ) : 1≤bandScale j := by
  unfold bandScale
  exact one_le_pow₀ (by norm_num)

theorem bandScale_pos (j : ℕ) : 0<bandScale j := by
  unfold bandScale
  positivity

theorem bandScale_sq_mul_midpoint (j : ℕ) :
    bandScale j ^ 2 * (midpoint j:ℝ)≤(cutoff (j+1):ℝ) := by
  have h : (2:ℕ)^(2*(gapHeight j+2))*midpoint j≤cutoff (j+1) := by
    rw [cutoff_succ]
    apply Nat.mul_le_mul_right
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h' : (2:ℝ)^(2*(gapHeight j+2))*(midpoint j:ℝ)≤(cutoff (j+1):ℝ) := by
    exact_mod_cast h
  unfold bandScale
  rw [← pow_mul]
  simpa only [Nat.mul_comm] using h'

theorem gapRadius_pos (j : ℕ) : 0<gapRadius j := by
  unfold gapRadius
  have h : (0:ℝ)<(midpoint j:ℝ) := by exact_mod_cast midpoint_pos j
  positivity

theorem gapRadius_eq (j : ℕ) :
    gapRadius j=bandScale j*(midpoint j:ℝ)/4 := by
  unfold gapRadius bandScale
  rw [pow_add]
  norm_num; ring

theorem midpoint_div_cutoff (j : ℕ) :
    (midpoint j:ℝ)/(cutoff j:ℝ)=(gapHeight j:ℝ) := by
  unfold midpoint
  push_cast
  have hd : (cutoff j:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt (cutoff_pos j))
  field_simp [hd]

theorem stage_exists (k : ℕ) : ∃ j : ℕ, k≤cutoff (j+1) := by
  refine ⟨k,?_⟩
  have h := cutoff_ge_succ (k+1)
  omega

def stage (k : ℕ) : ℕ := Nat.find (stage_exists k)

theorem stage_hi (k : ℕ) : k≤cutoff (stage k+1) := by
  unfold stage
  exact Nat.find_spec (stage_exists k)

theorem stage_lo {k : ℕ} (hk : 1<k) : cutoff (stage k)<k := by
  by_cases h : stage k=0
  · simpa [h,cutoff_zero] using hk
  · have hp : stage k-1<stage k := by omega
    have hn : ¬ k≤cutoff ((stage k-1)+1) := by
      apply Nat.find_min (stage_exists k)
      exact hp
    have he : stage k-1+1=stage k := by omega
    simpa only [he,not_le] using hn

theorem stage_eq_of_mem {j k : ℕ}
    (hlo : cutoff j<k) (hhi : k≤cutoff (j+1)) : stage k=j := by
  have hs : stage k≤j := Nat.find_min' (stage_exists k) hhi
  apply le_antisymm hs
  apply le_of_not_gt
  intro h
  have hcut := cutoff_strictMono.monotone (show stage k+1≤j by omega)
  exact (not_lt_of_ge ((stage_hi k).trans hcut)) hlo

theorem stage_mono : Monotone stage := by
  intro k l hkl
  exact Nat.find_min' (stage_exists k) (hkl.trans (stage_hi l))

/-- Monotone scale inside one stage: flat on the gap, then at least
square-root growth and eventually the ordinary integer scale. -/
def localScale (j k : ℕ) : ℝ :=
  if k<midpoint j then bandScale j*(midpoint j:ℝ)
  else max (k:ℝ) (bandScale j*Real.sqrt ((midpoint j:ℝ)*(k:ℝ)))

theorem localScale_ge (j k : ℕ) : (k:ℝ)≤localScale j k := by
  unfold localScale
  split
  next h =>
    have h1 : (k:ℝ)≤(midpoint j:ℝ) := by exact_mod_cast h.le
    calc
      (k:ℝ)≤(midpoint j:ℝ) := h1
      _ ≤ bandScale j*(midpoint j:ℝ) := le_mul_of_one_le_left (by positivity) (bandScale_ge_one j)
  next h => exact le_max_left _ _

theorem localScale_midpoint (j : ℕ) :
    localScale j (midpoint j)=bandScale j*(midpoint j:ℝ) := by
  unfold localScale
  rw [ite_eq_right (lt_irrefl _),Real.sqrt_mul_self (by positivity)]
  exact max_eq_right (le_mul_of_one_le_left (by positivity) (bandScale_ge_one j))

theorem localScale_mono (j : ℕ) : Monotone (localScale j) := by
  intro k l hkl
  unfold localScale
  by_cases hk : k<midpoint j
  · rw [ite_eq_left hk]
    by_cases hl : l<midpoint j
    · rw [ite_eq_left hl]
    · rw [ite_eq_right hl]
      have hm : (midpoint j:ℝ)≤(l:ℝ) := by exact_mod_cast (le_of_not_gt hl)
      have hs : (midpoint j:ℝ)≤Real.sqrt ((midpoint j:ℝ)*(l:ℝ)) := by
        apply Real.le_sqrt_of_sq_le
        simpa only [pow_two] using mul_le_mul_of_nonneg_left hm (show (0:ℝ)≤midpoint j by positivity)
      exact (mul_le_mul_of_nonneg_left hs (bandScale_pos j).le).trans (le_max_right _ _)
  · rw [ite_eq_right hk,ite_eq_right (not_lt_of_ge ((le_of_not_gt hk).trans hkl))]
    apply max_le_max
    · exact_mod_cast hkl
    · apply mul_le_mul_of_nonneg_left _ (bandScale_pos j).le
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hkl) (by positivity)

theorem localScale_cutoff (j : ℕ) :
    localScale j (cutoff (j+1))=(cutoff (j+1):ℝ) := by
  unfold localScale
  rw [ite_eq_right (not_lt_of_ge (midpoint_lt_cutoff j).le)]
  apply max_eq_left
  have h := bandScale_sq_mul_midpoint j
  have hD : (0:ℝ)≤(cutoff (j+1):ℝ) := by positivity
  have hs := Real.sq_sqrt (show (0:ℝ)≤(midpoint j:ℝ)*(cutoff (j+1):ℝ) by positivity)
  have hmul := mul_le_mul_of_nonneg_right h hD
  have hh : (bandScale j*Real.sqrt ((midpoint j:ℝ)*(cutoff (j+1):ℝ)))^2 ≤
      (cutoff (j+1):ℝ)^2 := by
    calc
      _ = bandScale j^2*((midpoint j:ℝ)*(cutoff (j+1):ℝ)) := by rw [mul_pow,hs]
      _ ≤ _ := by nlinarith only [hmul]
  exact le_of_sq_le_sq hh hD

def sizeScale (k : ℕ) : ℝ :=
  if k≤1 then 1 else localScale (stage k) k

theorem sizeScale_ge (k : ℕ) : (k:ℝ)≤sizeScale k := by
  unfold sizeScale
  by_cases h : k≤1
  · rw [ite_eq_left h]
    exact_mod_cast h
  · rw [ite_eq_right h]
    exact localScale_ge _ _

theorem sizeScale_pos (k : ℕ) : 0<sizeScale k := by
  by_cases h : k≤1
  · simp [sizeScale,h]
  · have hk : (0:ℝ)<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
    exact hk.trans_le (sizeScale_ge k)

theorem sizeScale_stage {j k : ℕ} (hlo : cutoff j<k) (hhi : k≤cutoff (j+1)) :
    sizeScale k=localScale j k := by
  have hc := cutoff_pos j
  have hk : ¬ k≤1 := by omega
  rw [sizeScale,ite_eq_right hk,stage_eq_of_mem hlo hhi]

theorem sizeScale_mono : Monotone sizeScale := by
  intro k l hkl
  by_cases hk : k≤1
  · rw [sizeScale,ite_eq_left hk]
    by_cases hl : l≤1
    · simp [sizeScale,hl]
    · exact (show (1:ℝ)≤l by exact_mod_cast (show 1≤l by omega)).trans (sizeScale_ge l)
  · have hl : ¬ l≤1 := by omega
    rw [sizeScale,ite_eq_right hk,sizeScale,ite_eq_right hl]
    have hji : stage k≤stage l := stage_mono hkl
    by_cases he : stage k=stage l
    · rw [he]
      exact localScale_mono _ hkl
    · have hsucc : stage k+1≤stage l := by omega
      calc
        _ ≤ localScale (stage k) (cutoff (stage k+1)) := localScale_mono _ (stage_hi k)
        _ = (cutoff (stage k+1):ℝ) := localScale_cutoff _
        _ ≤ (cutoff (stage l):ℝ) := by exact_mod_cast cutoff_strictMono.monotone hsucc
        _ ≤ (l:ℝ) := by exact_mod_cast (stage_lo (show 1<l by omega)).le
        _ ≤ _ := localScale_ge _ _

theorem sizeScale_cutoff (j : ℕ) : sizeScale (cutoff j)=(cutoff j:ℝ) := by
  cases j with
  | zero => norm_num [cutoff,sizeScale]
  | succ j =>
    rw [sizeScale_stage ((cutoff_lt_midpoint j).trans (midpoint_lt_cutoff j)) le_rfl]
    exact localScale_cutoff j

end ErdosReddy1976
