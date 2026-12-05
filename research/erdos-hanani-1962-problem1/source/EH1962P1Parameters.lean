module
public import EH1962P1Base

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Classical Topology

/-- Integer parameter for the grouped-geometric counterexample. -/
structure P1Param where
  M : ℕ
  large : 6 ≤ M

namespace P1Param
def D (p : P1Param) : ℕ := p.M+1
def mult (p : P1Param) : ℕ := 2*p.M-3
def lam (p : P1Param) : ℝ := 1/(p.M:ℝ)
def c0 (p : P1Param) : ℝ := (p.mult:ℝ)/(p.M:ℝ)

theorem M_pos (p : P1Param) : 0 < p.M := by have := p.large; omega
theorem D_ge (p : P1Param) : 7 ≤ p.D := by unfold D; have := p.large; omega
theorem D_pos (p : P1Param) : 0 < p.D := by have := p.D_ge; omega
theorem D_one_lt (p : P1Param) : 1 < p.D := by have := p.D_ge; omega
theorem mult_pos (p : P1Param) : 0 < p.mult := by unfold mult; have := p.large; omega
theorem mult_odd (p : P1Param) : Odd p.mult := by
  refine ⟨p.M-2,?_⟩
  unfold mult
  have := p.large
  omega
theorem mult_le (p : P1Param) : p.mult ≤ 2*p.D := by
  unfold mult D
  omega

theorem lam_pos (p : P1Param) : 0 < p.lam := by
  unfold lam
  exact one_div_pos.mpr (by exact_mod_cast p.M_pos)
theorem lam_le_quarter (p : P1Param) : p.lam ≤ 1/4 := by
  unfold lam
  have hM : (4:ℝ) ≤ p.M := by exact_mod_cast (show 4 ≤ p.M by have := p.large; omega)
  exact one_div_le_one_div_of_le (by norm_num) hM
theorem lam_mul_D (p : P1Param) : p.lam*(p.D:ℝ) = 1+p.lam := by
  unfold lam D
  push_cast
  have hM : (p.M:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt p.M_pos)
  field_simp [hM]
theorem mult_cast (p : P1Param) : (p.mult:ℝ) = 2*(p.M:ℝ)-3 := by
  unfold mult
  have hsub : 3 ≤ 2*p.M := by have := p.large; omega
  rw [Nat.cast_sub hsub]
  push_cast
  ring
theorem c0_eq (p : P1Param) : p.c0 = 2-3*p.lam := by
  unfold c0 lam
  rw [p.mult_cast]
  have hM : (p.M:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt p.M_pos)
  field_simp [hM]
theorem c0_pos (p : P1Param) : 0 < p.c0 := by
  unfold c0
  exact div_pos (by exact_mod_cast p.mult_pos) (by exact_mod_cast p.M_pos)
theorem gap_margin (p : P1Param) : 2-p.lam-p.c0 = 2*p.lam := by rw [p.c0_eq]; ring

/-- Any constant below two has an integer parameter with a strict
unsigned-mass margin. -/
theorem exists_margin (C : ℝ) (hC : C < 2) : ∃ p : P1Param, C < p.c0 := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max 6 (3/(2-C)))
  have hM6real : (6:ℝ) < M := (le_max_left _ _).trans_lt hM
  have hM6 : 6 ≤ M := by exact_mod_cast hM6real.le
  let p : P1Param := ⟨M,hM6⟩
  refine ⟨p,?_⟩
  rw [p.c0_eq]
  have hMpos : (0:ℝ) < M := by positivity
  have hM' : 3/(2-C) < (M:ℝ) := (le_max_right _ _).trans_lt hM
  have hmul := (div_lt_iff₀ (sub_pos.mpr hC)).mp hM'
  have hlam : 3*p.lam < 2-C := by
    unfold lam p
    rw [mul_one_div]
    exact (div_lt_iff₀ hMpos).mpr (by simpa only [mul_comm] using hmul)
  linarith

theorem startup_margin (p : P1Param) {C : ℝ} (hC : C < p.c0) :
    C*(1+p.lam) < 1+p.c0 := by
  have hl := p.lam_pos
  have hq := p.lam_le_quarter
  have hc2 : p.c0 < 2 := by rw [p.c0_eq]; linarith
  have hmul := mul_lt_mul_of_pos_right hC (show 0 < 1+p.lam by linarith)
  have hcprod : p.c0*p.lam < 1 := by
    have hh := mul_lt_mul_of_pos_right hc2 hl
    linarith
  nlinarith

def center (p : P1Param) (j : ℕ) : ℕ := j*p.D^(12*j)
def scale (p : P1Param) (j i : ℕ) : ℕ := p.D^(9*j-i)
def gap (p : P1Param) (j i : ℕ) : ℕ :=
  if 1 ≤ i ∧ i ≤ j then p.D^(3*j+i) else 0
def pad (p : P1Param) (j : ℕ) : ℕ := p.D^(7*j)
def fillerCount (p : P1Param) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 j, p.gap j i

def groupStart (p : P1Param) (j i : ℕ) : ℕ :=
  p.center j + 2 + p.mult*(i-1) + ∑ r ∈ Finset.Icc 1 (i-1),p.gap j r
def groupEnd (p : P1Param) (j i : ℕ) : ℕ :=
  p.groupStart j i+p.mult-1
def clusterEnd (p : P1Param) (j : ℕ) : ℕ := p.groupEnd j (6*j)
def focusEnd (p : P1Param) (j : ℕ) : ℕ := p.groupEnd j j+p.gap j j

end P1Param
end ErdosHanani1962
