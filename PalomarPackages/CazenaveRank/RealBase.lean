module

public import Charge
public import PolyCert
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace CazenaveRank.PolyCert

noncomputable def h (D : ℕ) : ℝ := (lower[D]! : ℝ)/(K:ℝ)
noncomputable def c (D : ℕ) : ℝ := (bound[D]! : ℝ)/(K:ℝ)
noncomputable def t (D : ℕ) : ℝ := (root[D]! : ℝ)/(S:ℝ)
noncomputable def b (D : ℕ) : ℝ := (hub[D]! : ℝ)/(K:ℝ)

theorem row_parts (D : ℕ) (h1 : 1≤D) (h2 : D≤54) :
    lower[D]!^2*D≤K^2 ∧ root[D]!≤25*S ∧
    2*lower[D]!*root[D]!≥bound[D]!*S ∧
    (let a : ℤ := lower[D]!
     let x : ℤ := root[D]!
     let m : ℤ := bound[D]!
     let p := a*x^3-m*x^2*S-a*x*S^2+(K:ℤ)*S^3
     let q := 3*a*x^2-2*m*x*S-a*S^2
     25*(S:ℤ)*q≤p ∧ -25*(S:ℤ)*q≤p) ∧
    2*D*hub[D]!≤(D-1)*K+2*D*lower[D]! ∧ bound[D]!≤hub[D]! := by
  have H := rowOK D h1 h2
  simp only [rowsOK,Bool.and_eq_true,decide_eq_true_eq] at H
  tauto

theorem inv_sqrt_lb (D : ℕ) (h1 : 1≤D) (h2 : D≤54) :
    h D ≤ 1/Real.sqrt (D:ℝ) := by
  have hd : 0<(D:ℝ) := by exact_mod_cast (show 0<D by omega)
  have hd' : 0<Real.sqrt (D:ℝ) := Real.sqrt_pos.2 hd
  have hs := Real.sq_sqrt hd.le
  have H := (row_parts D h1 h2).1
  have H' : ((lower[D]! : ℝ)^2)*(D:ℝ)≤(K:ℝ)^2 := by exact_mod_cast H
  have hk : 0<(K:ℝ) := by norm_num [K]
  have hL : 0≤(lower[D]! : ℝ) := by positivity
  have hl : (lower[D]! : ℝ)*Real.sqrt (D:ℝ) ≤ (K:ℝ) := by
    have he : ((lower[D]! : ℝ)*Real.sqrt (D:ℝ))^2 = (lower[D]! : ℝ)^2*(D:ℝ) := by rw [mul_pow,hs]
    have hq : 0≤(lower[D]! : ℝ)*Real.sqrt (D:ℝ) := mul_nonneg hL hd'.le
    nlinarith
  unfold h
  apply (div_le_div_iff₀ hk hd').mpr
  simpa using hl

end CazenaveRank.PolyCert
#print axioms CazenaveRank.PolyCert.inv_sqrt_lb
