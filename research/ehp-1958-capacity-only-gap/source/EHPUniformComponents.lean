module
public import EHPUniformBase
public import EHPUniformCircleCapacity
public import GHRAOneEquilibrium
public import GHRAOneBump
public import GHRAOneIsolation
public import GHRAOneComponents
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace GHRAOne
open Set Filter MeasureTheory Polynomial
open scoped BigOperators Classical Topology

private theorem uniform_scaled_dist {c : ℝ} (hc : 0 ≤ c) (u v : ℂ) :
    dist ((c : ℂ) * u) ((c : ℂ) * v) = c * dist u v := by
  simp only [dist_eq_norm]
  rw [← mul_sub, norm_mul, Complex.norm_of_nonneg hc]

private theorem uniform_outlier_dist (D : ℝ) (hD : 0 ≤ D) (z : ℂ) :
    D - ‖z‖ ≤ dist z (D : ℂ) := by
  simpa only [Complex.norm_of_nonneg hD, dist_eq_norm, norm_sub_rev (D : ℂ) z]
    using norm_sub_norm_le (D : ℂ) z

/-- Preserve isolated components when scaling the unit-circle sample by c
and adding repeated copies of a fixed sufficiently distant point. The
polynomial is the actual product of all indexed linear factors, including
the repeated distant root. -/
theorem circleOutlier_scaled_sample
    {m k : ℕ} (hm : 2 ≤ m) {c D : ℝ} (hc : 0 < c)
    (hB : 1 ≤ D-3*c) (hpow : 1 ≤ c^m*(D-3*c)^k)
    (x : Fin m → unitCircleSet) (good : Finset (Fin m)) (r : ℝ)
    (hr : 0 < r)
    (hsep : ∀ i ∈ good, ∀ j : Fin m, j ≠ i → r < dist (x i) (x j))
    (hcircle : ∀ i ∈ good, ∀ z : ℂ, dist z (x i : ℂ) = r →
      1 ≤ ∏ j : Fin m, dist z (x j : ℂ)) :
    ∃ p : Polynomial ℂ, admissible (circleOutlierSet c D) (m+k) p ∧
      good.card ≤ componentCount p := by
  classical
  have hxnorm (i : Fin m) : ‖(x i : ℂ)‖ = 1 := (x i).property
  have hscalednorm (i : Fin m) : ‖(c : ℂ)*(x i : ℂ)‖ = c := by
    rw [norm_mul, Complex.norm_of_nonneg hc.le, hxnorm, mul_one]
  have hr2 (i : Fin m) (hi : i ∈ good) : r < 2 := by
    letI : Nontrivial (Fin m) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by simpa using (show 1 < m by omega))
    obtain ⟨j,hj⟩ := exists_ne i
    have hd := hsep i hi j hj
    change r < dist (x i : ℂ) (x j : ℂ) at hd
    have ht := dist_le_norm_add_norm (x i : ℂ) (x j : ℂ)
    have ht' : dist (x i : ℂ) (x j : ℂ) ≤ (1:ℝ)+1 := by
      simpa only [hxnorm] using ht
    exact hd.trans_le (by linarith)
  have hD : 0 ≤ D := by linarith
  let y₁ : Fin m → circleOutlierSet c D := fun i =>
    ⟨(c : ℂ) * (x i : ℂ), Or.inl (hscalednorm i)⟩
  let y₂ : Fin k → circleOutlierSet c D := fun _ =>
    ⟨(D : ℂ), Or.inr rfl⟩
  let y : Fin (m+k) → circleOutlierSet c D := Fin.append y₁ y₂
  let G : Finset (Fin (m+k)) := good.map (Fin.castAddEmb k)
  have hleft (i : Fin m) :
      (y (Fin.castAdd k i) : ℂ) = (c : ℂ)*(x i : ℂ) := by
    simp only [y, Fin.append_left, y₁]
  have hright (i : Fin k) : (y (Fin.natAdd m i) : ℂ) = (D : ℂ) := by
    simp only [y, Fin.append_right, y₂]
  have hscale_sep : ∀ a ∈ G, ∀ b : Fin (m+k), b ≠ a →
      c*r < dist (y a) (y b) := by
    intro a ha b
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
    change b ≠ Fin.castAdd k i → c*r < dist
      (y (Fin.castAdd k i) : ℂ) (y b : ℂ)
    refine Fin.addCases (motive := fun j => j ≠ Fin.castAdd k i →
      c*r < dist (y (Fin.castAdd k i) : ℂ) (y j : ℂ)) ?_ ?_ b
    · intro j hj
      simp only [hleft,uniform_scaled_dist hc.le]
      have hj' : j ≠ i := fun h => hj (congrArg (Fin.castAdd k) h)
      exact mul_lt_mul_of_pos_left (hsep i hi j hj') hc
    · intro j _
      rw [hright,hleft,dist_comm]
      have hh := uniform_outlier_dist D hD ((c:ℂ)*(x i : ℂ))
      rw [hscalednorm] at hh
      rw [dist_comm] at hh
      have hc2 := mul_lt_mul_of_pos_left (hr2 i hi) hc
      linarith
  have hscale_circle : ∀ a ∈ G, ∀ z : ℂ, dist z (y a : ℂ) = c*r →
      1 ≤ ∏ j : Fin (m+k), dist z (y j : ℂ) := by
    intro a ha z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
    change dist z (y (Fin.castAdd k i) : ℂ) = c*r at hz
    have hzn : ‖z‖ ≤ 3*c := by
      have hh : ‖z‖ ≤ ‖z - (y (Fin.castAdd k i) : ℂ)‖ +
          ‖(y (Fin.castAdd k i) : ℂ)‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (z-(y (Fin.castAdd k i) : ℂ)) (y (Fin.castAdd k i) : ℂ)
      rw [←dist_eq_norm, hz, hleft, hscalednorm] at hh
      have hh2 := mul_lt_mul_of_pos_left (hr2 i hi) hc
      linarith
    let w : ℂ := z/(c : ℂ)
    have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have hwz : (c : ℂ)*w = z := by
      dsimp [w]
      field_simp
    have hdist (j : Fin m) : dist z (y (Fin.castAdd k j) : ℂ) =
        c*dist w (x j : ℂ) := by
      rw [hleft, ←hwz, uniform_scaled_dist hc.le]
    have hw : dist w (x i : ℂ) = r := by
      rw [hdist] at hz
      exact mul_left_cancel₀ hc.ne' hz
    have hprod : (∏ j : Fin m, dist z (y (Fin.castAdd k j) : ℂ)) =
        c^m * ∏ j : Fin m, dist w (x j : ℂ) := by
      calc
        _ = ∏ j : Fin m, c * dist w (x j : ℂ) :=
          Finset.prod_congr rfl (fun j _ => hdist j)
        _ = _ := by rw [Finset.prod_mul_distrib, Fin.prod_const]
    have hout : D-3*c ≤ dist z (D : ℂ) :=
      (sub_le_sub_left hzn D).trans (uniform_outlier_dist D hD z)
    have hprodout : (∏ j : Fin k, dist z (y (Fin.natAdd m j) : ℂ)) =
        (dist z (D : ℂ))^k := by
      simp only [hright, Fin.prod_const]
    have hleftlower : c^m ≤ c^m * ∏ j : Fin m, dist w (x j : ℂ) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (hcircle i hi w hw) (pow_nonneg hc.le m)
    have hrightlower : (D-3*c)^k ≤ (dist z (D : ℂ))^k :=
      pow_le_pow_left₀ (by linarith) hout k
    rw [Fin.prod_univ_add, hprod, hprodout]
    exact hpow.trans (mul_le_mul_of_nonneg hleftlower hrightlower
      (pow_nonneg hc.le m) (pow_nonneg dist_nonneg k))
  have hcount := isolated_roots_component_lower y G (c*r)
    (mul_pos hc hr) hscale_sep hscale_circle
  refine ⟨rootPolynomial y,rootPolynomial_admissible y,?_⟩
  simpa only [G, Finset.card_map] using hcount

/-- The large-degree sample on the capacity-one unit circle is supplied
by the previously verified equilibrium and isolation theorems. -/
theorem uniform_unit_circle_samples (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε < 1/2) :
    ∀ᶠ m : ℕ in atTop, ∃ (x : Fin m → unitCircleSet)
      (good : Finset (Fin m)) (r : ℝ),
      0 < r ∧ (1-2*ε)*(m:ℝ) ≤ (good.card:ℝ) ∧
      (∀ i ∈ good, ∀ j : Fin m, j ≠ i → r < dist (x i) (x j)) ∧
      (∀ i ∈ good, ∀ z : ℂ, dist z (x i : ℂ) = r →
        1 ≤ ∏ j : Fin m, dist z (x j : ℂ)) := by
  obtain ⟨μ,hμ⟩ := capacityOne_equilibrium unitCircle_compact unitCircle_nonempty unitCircle_capacityOne
  obtain ⟨σ,hσ⟩ := equilibrium_positiveLaw unitCircle_compact hμ hε
  exact positiveLaw_many_isolated unitCircle_compact hσ hε hε1

/-- For any prescribed fraction strictly below 1, a single fixed
circle-plus-outlier set supports larger component fraction in all
sufficiently large degrees. The positive radius c can be arbitrarily small. -/
theorem circleOutlier_many_components {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (t : ℝ) (ht : t < 1) :
    ∃ D : ℝ, 3*c < D ∧ 2 < D+c ∧ ∀ᶠ n : ℕ in atTop,
      ∃ p : Polynomial ℂ, admissible (circleOutlierSet c D) n p ∧
        t*(n:ℝ) < (componentCount p:ℝ) := by
  let δ : ℝ := min (1-t) (1/2)
  have hδ : 0 < δ := lt_min (sub_pos.mpr ht) (by norm_num)
  have hδ1 : δ ≤ 1/2 := min_le_right _ _
  have hδt : t ≤ 1-δ := by
    have h := (show δ ≤ 1-t from min_le_left _ _)
    linarith
  let ε : ℝ := δ/8
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε < 1/2 := by dsimp [ε]; linarith
  obtain ⟨d,hd⟩ := exists_nat_gt (4/δ)
  have hdδ : 4 < (d:ℝ)*δ := (div_lt_iff₀ hδ).mp hd
  have hdposR : 0 < (d:ℝ) := by
    by_contra h
    have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hδ.le
    linarith
  have hdpos : 0 < d := by exact_mod_cast hdposR
  let B : ℝ := (c^d)⁻¹
  let D : ℝ := 3*c+B
  have hcd : 0 < c^d := pow_pos hc _
  have hB : 1 ≤ B := (one_le_inv₀ hcd).mpr (pow_le_one₀ hc.le hc1.le)
  have hD : 3*c < D := by dsimp [D]; linarith
  have hcdle : c^d ≤ c := by
    calc
      c^d ≤ c^1 := (pow_le_pow_iff_right_of_lt_one₀ hc hc1).mpr
        (show 1 ≤ d by omega)
      _ = c := pow_one c
  have hcB : 1 ≤ c*B := by
    change 1 ≤ c*(c^d)⁻¹
    rw [←div_eq_mul_inv]
    exact (one_le_div₀ hcd).mpr hcdle
  have hfar : 2 < D+c := by
    by_contra hf
    have hh := mul_le_mul_of_nonneg_left
      (le_of_not_gt hf) hc.le
    dsimp [D] at hh
    nlinarith only [hh,hcB,sq_nonneg (2*c-1/2)]
  refine ⟨D,hD,hfar,?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.1 (uniform_unit_circle_samples ε hε hε1)
  obtain ⟨L,hL⟩ := exists_nat_gt (4*(d:ℝ)/δ)
  have hLδ : 4*(d:ℝ) < (L:ℝ)*δ := (div_lt_iff₀ hδ).mp hL
  filter_upwards [eventually_ge_atTop ((M+2)*(d+1)), eventually_ge_atTop L]
    with n hn hnL
  let q : ℕ := n/(d+1)
  let a : ℕ := n%(d+1)
  let m : ℕ := d*q
  let k : ℕ := q+a
  have hq : M+2 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < d+1)).mpr hn
  have ha : a ≤ d := Nat.le_of_lt_succ (Nat.mod_lt n (by omega : 0 < d+1))
  have hmk : m+k=n := by
    have h : (d+1)*q+a=n := Nat.div_add_mod n (d+1)
    rw [Nat.add_mul, one_mul] at h
    change d*q+(q+a)=n
    omega
  have hmge : q ≤ m := by
    change q ≤ d*q
    simpa only [one_mul] using Nat.mul_le_mul_right q (show 1 ≤ d by omega)
  have hm2 : 2 ≤ m := by omega
  have hqk : q ≤ k := Nat.le_add_right q a
  have hqR : (q:ℝ) ≤ (n:ℝ) := by
    exact_mod_cast (hmge.trans (show m ≤ n by omega))
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmkR : (m:ℝ)+(k:ℝ)=(n:ℝ) := by exact_mod_cast hmk
  have hmR : (m:ℝ)=(d:ℝ)*(q:ℝ) := by simp only [m,Nat.cast_mul]
  have hkR : (k:ℝ)=(q:ℝ)+(a:ℝ) := by simp only [k,Nat.cast_add]
  have hmq : (d:ℝ)*(q:ℝ) ≤ (n:ℝ) := by
    rw [←hmR]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hqsmall : (q:ℝ) ≤ δ/4*(n:ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hdδ.le (Nat.cast_nonneg (α:=ℝ) q)
    have h2 := mul_le_mul_of_nonneg_left hmq hδ.le
    nlinarith only [h1,h2]
  have hasmall : (a:ℝ) ≤ δ/4*(n:ℝ) := by
    have haR : (a:ℝ) ≤ (d:ℝ) := by exact_mod_cast ha
    have hnLR : (L:ℝ) ≤ (n:ℝ) := by exact_mod_cast hnL
    have h1 := mul_le_mul_of_nonneg_right hnLR hδ.le
    nlinarith only [haR,hLδ,h1]
  have hmlower : (1-δ/2)*(n:ℝ) ≤ (m:ℝ) := by
    nlinarith only [hmkR,hkR,hqsmall,hasmall]
  have hcoef : 0 ≤ 1-2*ε := by linarith
  have hcountlt : t*(n:ℝ) < (1-2*ε)*(m:ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hmlower hcoef
    have h2 := mul_le_mul_of_nonneg_right hδt hnpos.le
    have h3 : 0 < δ*(n:ℝ) := mul_pos hδ hnpos
    have h4 : 0 ≤ δ^2*(n:ℝ) := by positivity
    dsimp [ε] at h1 ⊢
    nlinarith only [h1,h2,h3,h4]
  have hDB : D-3*c=B := by dsimp only [D]; ring
  have hpower : 1 ≤ c^m*(D-3*c)^k := by
    rw [hDB]
    calc
      1 = (c^d*B)^q := by simp only [B,mul_inv_cancel₀ hcd.ne',one_pow]
      _ = c^m*B^q := by rw [mul_pow, ←pow_mul] <;> rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hB hqk) (pow_nonneg hc.le m)
  obtain ⟨x,good,r,hr,hcount,hsep,hcircle⟩ := hM m (by omega)
  obtain ⟨p,hp,hpcount⟩ := circleOutlier_scaled_sample hm2 hc
    (hDB.symm ▸ hB) hpower x good r hr hsep hcircle
  refine ⟨p,hmk ▸ hp,?_⟩
  exact hcountlt.trans_le (hcount.trans (by exact_mod_cast hpcount))

#print axioms circleOutlier_scaled_sample
#print axioms circleOutlier_many_components
end GHRAOne
