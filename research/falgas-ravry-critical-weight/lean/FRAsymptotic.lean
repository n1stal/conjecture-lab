import FRQuantitative

/-! Original-family, uniform-as-family-size-goes-to-infinity, main theorem. -/
namespace FalgasRavry
open Filter Finset
open scoped Topology

noncomputable def leading (l:ℕ) (n m:ℝ) : ℝ :=
  m*(logTwo m/2)^l / l.factorial + n^(l+1)/(l+1).factorial

theorem relative_bound {α:Type*} [DecidableEq α] [Fintype α] {F:Family α}
    (hF:UnionClosed F) (hS:Separating F) (hm:0<F.card) (k:ℕ)
    (hd:2≤logTwo F.card) (hmd:(logTwo F.card)^3 ≤ (F.card:ℝ)) :
    (1 - 3*((k:ℝ)+1)*((k:ℝ)+2)/logTwo F.card) *
      leading (k+1) (Fintype.card α) F.card ≤ (weight (k+1) F:ℝ) := by
  have h := quantitative_bound hF hS hm k hd hmd
  dsimp only at h
  have hp : 0<logTwo F.card := lt_of_lt_of_le (by norm_num) hd
  have hf : (0:ℝ)<(k+1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hb : (0:ℝ)<(k:ℝ)+2 := by positivity
  have hC : ((k+1+1).factorial:ℝ) = ((k:ℝ)+2)*(k+1).factorial := by
    rw [Nat.factorial_succ (k+1),Nat.cast_mul]; push_cast; ring
  unfold leading
  rw [hC]
  apply (mul_le_mul_iff_of_pos_right (mul_pos (mul_pos hp hb) hf)).mp
  calc
    _ = (logTwo F.card-3*((k:ℝ)+1)*((k:ℝ)+2))*(((k:ℝ)+2)*
      ((F.card:ℝ)*(logTwo F.card/2)^(k+1)) + (Fintype.card α:ℝ)^(k+2)) := by
        field_simp
    _ ≤ _ := by
      convert h using 1 <;> ring

lemma eventual_parameters (K : ℝ) :
    ∀ᶠ m : ℕ in atTop, 0<m ∧ K≤logTwo m ∧ (logTwo m)^3≤(m:ℝ) := by
  have hL : 0<Real.log 2 := Real.log_pos (by norm_num)
  have grow : Tendsto (fun m:ℕ => logTwo m) atTop atTop := by
    simpa [logTwo,div_eq_mul_inv] using
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const (inv_pos.mpr hL))
  have tinyReal : Tendsto (fun x:ℝ => (logTwo x)^3 / x) atTop (𝓝 0) := by
    have z := Real.tendsto_pow_log_div_mul_add_atTop ((Real.log 2)^3) 0 3 (pow_ne_zero _ hL.ne')
    apply z.congr
    intro x
    simp [logTwo,div_pow,div_div,mul_comm]
  have tiny : Tendsto (fun m:ℕ => (logTwo m)^3/(m:ℝ)) atTop (𝓝 0) :=
    tinyReal.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ), (tendsto_atTop.1 grow K),
    tiny.eventually_lt_const (by norm_num : (0:ℝ)<1)] with m hm hg ht
  refine ⟨hm,hg,?_⟩
  have m0 : 0<(m:ℝ) := by exact_mod_cast hm
  simpa using (div_le_iff₀ m0).mp ht.le

/-- Stronger unconditioned version of Conjecture 4: no relation between n and
m is imposed. The quantifier on m is independent of n and of the family. -/
theorem conjecture_four_uniform (l:ℕ) (hl:1≤l) (ε:ℝ) (hε:0<ε) :
    ∀ᶠ m:ℕ in atTop, ∀ (n:ℕ) (F:Family (Fin n)), F.card=m → UnionClosed F →
      Separating F → (1-ε)*leading l n m ≤ (weight l F:ℝ) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show l≠0 by omega)
  subst l
  let K : ℝ := 3*((k:ℝ)+1)*((k:ℝ)+2)
  filter_upwards [eventual_parameters (max 2 (K/ε))] with m hp
  obtain ⟨hm,hr,hmd⟩ := hp
  have hd : 2≤logTwo m := (le_max_left _ _).trans hr
  have rate : K/logTwo m≤ε := by
    apply (div_le_iff₀ (by linarith only [hd] : 0<logTwo m)).mpr
    have h := (div_le_iff₀ hε).mp ((le_max_right 2 _).trans hr)
    linarith
  intro n F hcard hUC hsep
  have rr := relative_bound hUC hsep (by simpa [hcard] using hm) k (by simpa [hcard] using hd)
     (by simpa [hcard] using hmd)
  rw [hcard,Fintype.card_fin] at rr
  have hv : 0≤leading (k+1) n m := by
    unfold leading
    have hl0 : 0≤logTwo m := by linarith
    positivity
  exact (mul_le_mul_of_nonneg_right (show 1-ε≤1-K/logTwo m by linarith) hv).trans rr

/-- Conjecture 2 in a stronger scale-free form, with the literal incidence
weight and explicit n²+ m log₂(m) leading term. -/
theorem conjecture_two_uniform (ε:ℝ) (hε:0<ε) :
    ∀ᶠ m:ℕ in atTop, ∀ (n:ℕ) (F:Family (Fin n)), F.card=m → UnionClosed F →
      Separating F → (1-ε)*(((m:ℝ)*logTwo m + (n:ℝ)^2)/2) ≤ (total F:ℝ) := by
  filter_upwards [conjecture_four_uniform 1 (by omega) ε hε] with m h
  intro n F hC hU hS
  have v := h n F hC hU hS
  have e : total F = weight 1 F := by simp [total,weight]
  have he : leading 1 n m = ((m:ℝ)*logTwo m + (n:ℝ)^2)/2 := by
    unfold leading
    norm_num [Nat.factorial]
    ring
  simpa only [he,←e] using v

#print axioms conjecture_four_uniform
#print axioms conjecture_two_uniform
end FalgasRavry
