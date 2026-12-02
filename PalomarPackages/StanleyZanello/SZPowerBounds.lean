module
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section
namespace SZ
open scoped BigOperators

theorem power_tail_bound (p l : ℕ) (d C : ℕ→ℝ)
    (hC : ∀ j∈Finset.Ico l (p+l+1), |d j|≤C j)
    (x : ℝ) (hx : 0≤x) :
    |∑ j∈Finset.Ico l (p+l+1), d j*x^(p+l-j)| ≤
      (∑ j∈Finset.Ico l (p+l+1), C j)*(x+1)^p := by
  calc
    _ ≤ ∑ j∈Finset.Ico l (p+l+1), |d j*x^(p+l-j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j∈Finset.Ico l (p+l+1), C j*(x+1)^p := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul,abs_pow,abs_of_nonneg hx]
      have he : p+l-j≤p := by
        have := (Finset.mem_Ico.mp hj).1
        omega
      have hpow : x^(p+l-j)≤(x+1)^p :=
        (pow_le_pow_left₀ hx (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith) he)
      exact mul_le_mul (hC j hj) hpow (by positivity) ((abs_nonneg _).trans (hC j hj))
    _ = _ := by rw [Finset.sum_mul]

theorem central_pow_expansion (p : ℕ) (x a : ℝ) :
    (x+a)^(p+3)-(x-a)^(p+3)-2*a*(↑(p+3):ℝ)*x^(p+2) =
      ∑ j∈Finset.Ico 3 (p+3+1), ((a^j-(-a)^j)*((p+3).choose j:ℝ))*x^(p+3-j) := by
  let n := p+3
  let f := fun j : ℕ => (a^j-(-a)^j)*(n.choose j:ℝ)*x^(n-j)
  have he : (x+a)^n-(x-a)^n = ∑ j∈Finset.range (n+1), f j := by
    rw [add_comm x a,show x-a=(-a)+x by ring,add_pow,add_pow,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [f]
    ring
  have hf : (∑ j∈Finset.range 3, f j) = 2*a*(n:ℝ)*x^(p+2) := by
    norm_num [Finset.sum_range_succ,f,Nat.choose_one_right]
    have hh : n-1=p+2 := by omega
    rw [hh]
    ring
  change (x+a)^n-(x-a)^n-2*a*(n:ℝ)*x^(p+2)=_
  rw [he,←Finset.sum_range_add_sum_Ico f (by omega : 3≤n+1),hf]
  ring

theorem central_pow_bound (p:ℕ) (a:ℝ) (_ha:0≤a) :
    ∃ C:ℝ,0≤C ∧ ∀ x:ℝ,0≤x →
      |(x+a)^(p+3)-(x-a)^(p+3)-2*a*(↑(p+3):ℝ)*x^(p+2)|≤C*(x+1)^p := by
  let d := fun j : ℕ => (a^j-(-a)^j)*((p+3).choose j:ℝ)
  refine ⟨∑ j∈Finset.Ico 3 (p+3+1), |d j|,Finset.sum_nonneg (fun _ _=>abs_nonneg _),?_⟩
  intro x hx
  rw [central_pow_expansion]
  exact power_tail_bound p 3 d (fun j=>|d j|) (fun _ _=>le_refl _) x hx

theorem sym_pow_expansion (p : ℕ) (x a : ℝ) :
    (x+a)^(p+2)+(x-a)^(p+2)-2*x^(p+2) =
      ∑ j∈Finset.Ico 2 (p+2+1), ((a^j+(-a)^j)*((p+2).choose j:ℝ))*x^(p+2-j) := by
  let n := p+2
  let f := fun j : ℕ => (a^j+(-a)^j)*(n.choose j:ℝ)*x^(n-j)
  have he : (x+a)^n+(x-a)^n = ∑ j∈Finset.range (n+1), f j := by
    rw [add_comm x a,show x-a=(-a)+x by ring,add_pow,add_pow,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [f]
    ring
  have hf : (∑ j∈Finset.range 2, f j) = 2*x^n := by
    norm_num [Finset.sum_range_succ,f,Nat.choose_one_right]
  change (x+a)^n+(x-a)^n-2*x^n=_
  rw [he,←Finset.sum_range_add_sum_Ico f (by omega : 2≤n+1),hf]
  ring

theorem sym_pow_bound (p : ℕ) (B : ℝ) (_hB : 0≤B) (x a:ℝ) (hx:0≤x) (ha:|a|≤B) :
    |(x+a)^(p+2)+(x-a)^(p+2)-2*x^(p+2)| ≤
      (∑ j∈Finset.Ico 2 (p+2+1), 2*B^j*((p+2).choose j:ℝ))*(x+1)^p := by
  rw [sym_pow_expansion]
  let d := fun j : ℕ => (a^j+(-a)^j)*((p+2).choose j:ℝ)
  let C := fun j : ℕ => 2*B^j*((p+2).choose j:ℝ)
  apply power_tail_bound p 2 d C _ x hx
  intro j hj
  dsimp [d,C]
  rw [abs_mul,show |((p+2).choose j:ℝ)| = ((p+2).choose j:ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have h1 := abs_add_le (a^j) ((-a)^j)
  rw [abs_pow,abs_pow,abs_neg] at h1
  have h2 := pow_le_pow_left₀ (abs_nonneg _) ha j
  linarith

theorem trunc_sym_pow_bound (p:ℕ)(B:ℝ)(hB:0≤B) :
    ∃ C:ℝ,0≤C ∧ ∀ x a:ℝ, |a|≤B →
      |(max (x+a) 0)^(p+2)+(max (x-a) 0)^(p+2)-2*(max x 0)^(p+2)|≤C*(max x 0+1)^p := by
  let C₁ : ℝ := ∑ j∈Finset.Ico 2 (p+2+1), 2*B^j*((p+2).choose j:ℝ)
  let C₂ := 4*(2*B)^(p+2)
  have h1 : 0≤C₁ := Finset.sum_nonneg (fun j hj=>by positivity)
  have h2 : 0≤C₂ := by positivity
  refine ⟨C₁+C₂,add_nonneg h1 h2,?_⟩
  intro x a ha
  have hba := abs_le.mp ha
  by_cases hx : B≤x
  · have hx0 : 0≤x := hB.trans hx
    rw [max_eq_left (by linarith : 0≤x+a),max_eq_left (by linarith : 0≤x-a),max_eq_left hx0]
    exact (sym_pow_bound p B hB x a hx0 ha).trans
      (mul_le_mul_of_nonneg_right (by linarith : C₁≤C₁+C₂) (by positivity))
  · have hxa : max (x+a) 0≤2*B := max_le (by linarith) (by linarith)
    have hxb : max (x-a) 0≤2*B := max_le (by linarith) (by linarith)
    have hxc : max x 0≤2*B := max_le (by linarith) (by linarith)
    have ha0 : 0≤(max (x+a) 0)^(p+2) := by positivity
    have hb0 : 0≤(max (x-a) 0)^(p+2) := by positivity
    have hc0 : 0≤(max x 0)^(p+2) := by positivity
    have ha1 := pow_le_pow_left₀ (le_max_right (x+a) (0:ℝ)) hxa (p+2)
    have hb1 := pow_le_pow_left₀ (le_max_right (x-a) (0:ℝ)) hxb (p+2)
    have hc1 := pow_le_pow_left₀ (le_max_right x (0:ℝ)) hxc (p+2)
    have habs : |(max (x+a) 0)^(p+2)+(max (x-a) 0)^(p+2)-2*(max x 0)^(p+2)|≤C₂ := by
      apply abs_le.mpr
      dsimp [C₂]
      constructor <;> linarith
    have hpow : 1≤(max x 0+1)^p := one_le_pow₀ (by have := le_max_right x (0:ℝ); linarith)
    exact habs.trans ((by linarith : C₂≤C₁+C₂).trans (le_mul_of_one_le_right (add_nonneg h1 h2) hpow))

end SZ
