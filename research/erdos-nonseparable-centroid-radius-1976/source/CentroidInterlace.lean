module
public import CentroidBase
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Option
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section
noncomputable section
namespace Erdos1976Centroid
open Polynomial Finset
open scoped BigOperators Classical

/-- Reordering the distinct real roots does not change their polynomial. -/
theorem rootPoly_sort {n : ℕ} (x : Fin n → ℝ) (hinj : Function.Injective x) :
    ∃ y : Fin n → ℝ, StrictMono y ∧ rootPoly y = rootPoly x ∧
      ∀ i, ∃ j, y i = x j := by
  classical
  let S : Finset ℝ := Finset.univ.image x
  have hcard : S.card = n := by
    simp [S, Finset.card_image_of_injective _ hinj]
  let e := S.orderEmbOfFin hcard
  let y : Fin n → ℝ := e
  have hmono : StrictMono y := e.strictMono
  have himage : Finset.univ.image y = S := S.image_orderEmbOfFin_univ hcard
  refine ⟨y, hmono, ?_, ?_⟩
  · unfold rootPoly
    calc
      (∏ i, (X - C (y i))) = ∏ t ∈ Finset.univ.image y, (X - C t) :=
        (Finset.prod_image (s := Finset.univ) (f := fun t : ℝ => X - C t) hmono.injective.injOn).symm
      _ = ∏ t ∈ S, (X - C t) := by rw [himage]
      _ = ∏ i, (X - C (x i)) := Finset.prod_image (s := Finset.univ) (f := fun t : ℝ => X - C t) hinj.injOn
  · intro i
    have hi : y i ∈ S := by
      rw [← himage]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
    exact ⟨j, hj.symm⟩

private theorem neg_pow_sq (k : ℕ) : (-1:ℝ)^k * (-1:ℝ)^k = 1 := by
  rw [← mul_pow]
  norm_num

/-- The sign of the product is the parity of the number of roots to the right. -/
theorem rootPoly_signed_eval_pos {n : ℕ} (x : Fin n → ℝ) (t : ℝ)
    (ht : ∀ i, t ≠ x i) :
    0 < (-1:ℝ)^((Finset.univ.filter fun i => t < x i).card) *
      (rootPoly x).eval t := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i => t < x i
  have hp : (rootPoly x).eval t =
      (-1:ℝ)^S.card * ∏ i, |t - x i| := by
    rw [eval_rootPoly]
    calc
      (∏ i, (t - x i)) =
          ∏ i, ((if t < x i then (-1:ℝ) else 1) * |t - x i|) := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases h : t < x i
        · rw [if_pos h, abs_of_neg (sub_neg.mpr h)]
          ring
        · rw [if_neg h, abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h)), one_mul]
      _ = (-1:ℝ)^S.card * ∏ i, |t - x i| := by
        rw [Finset.prod_mul_distrib, Finset.prod_ite]
        simp [S]
  change 0 < (-1:ℝ)^S.card * (rootPoly x).eval t
  rw [hp, ← mul_assoc, neg_pow_sq, one_mul]
  exact Finset.prod_pos fun i _ => abs_pos.mpr (sub_ne_zero.mpr (ht i))

/-- In the gap after ordered root i there are exactly n−1−i negative factors. -/
theorem rootPoly_gap_sign {n : ℕ} (x : Fin n → ℝ) (hmono : StrictMono x)
    (i : Fin (n-1)) {t : ℝ}
    (hl : x ⟨i.val, by omega⟩ < t) (hr : t < x ⟨i.val+1, by omega⟩) :
    0 < (-1:ℝ)^(n-1-i.val) * (rootPoly x).eval t := by
  classical
  let j : Fin n := ⟨i.val, by omega⟩
  let k : Fin n := ⟨i.val+1, by omega⟩
  have hlt (u : Fin n) : t < x u ↔ j < u := by
    constructor
    · intro hu
      by_contra h
      exact (not_lt_of_ge (hmono.monotone (le_of_not_gt h))) (hl.trans hu)
    · intro hu
      have hku : k ≤ u := by
        change i.val+1 ≤ u.val
        change i.val < u.val at hu
        omega
      exact hr.trans_le (hmono.monotone hku)
  have hne (u : Fin n) : t ≠ x u := by
    by_cases hu : j < u
    · exact ne_of_lt ((hlt u).mpr hu)
    · exact ne_of_gt ((hmono.monotone (le_of_not_gt hu)).trans_lt hl)
  have hs : (Finset.univ.filter fun u => t < x u) = Finset.Ioi j := by
    ext u
    simp [hlt]
  have hc : (Finset.univ.filter fun u => t < x u).card = n-1-i.val := by
    rw [hs, Fin.card_Ioi]
  have h := rootPoly_signed_eval_pos x t hne
  rwa [hc] at h

/-- The n−1 critical points of a monic polynomial with distinct real roots
are strictly interlaced, with alternating signs, and exhaust the critical points. -/
theorem critical_interlace {n : ℕ} (hn : 2≤n) (x : Fin n → ℝ)
    (hinj : Function.Injective x) (a b : ℝ)
    (hinside : ∀ i, a < x i ∧ x i < b) :
    ∃ c : Fin (n-1) → ℝ, StrictMono c ∧
      (∀ i, a < c i ∧ c i < b) ∧
      (∀ i, (rootPoly x).derivative.eval (c i) = 0) ∧
      (∀ i, 0 < (-1:ℝ)^(n-1-i.val) * (rootPoly x).eval (c i)) ∧
      (∀ t, (rootPoly x).derivative.eval t = 0 → ∃ i, t = c i) := by
  classical
  obtain ⟨y, hy, hpoly, hperm⟩ := rootPoly_sort x hinj
  have hyinside : ∀ i, a < y i ∧ y i < b := by
    intro i
    obtain ⟨j,hj⟩ := hperm i
    simpa [hj] using hinside j
  let L (i : Fin (n-1)) : Fin n := ⟨i.val, by omega⟩
  let R (i : Fin (n-1)) : Fin n := ⟨i.val+1, by omega⟩
  have hex (i : Fin (n-1)) : ∃ t : ℝ, y (L i) < t ∧ t < y (R i) ∧
      (rootPoly y).derivative.eval t = 0 := by
    have hlt : y (L i) < y (R i) := hy (by change i.val < i.val+1; omega)
    obtain ⟨t,ht,hzero⟩ := exists_deriv_eq_zero hlt (Polynomial.differentiable (rootPoly y)).continuous.continuousOn
      ((eval_rootPoly_at y (L i)).trans (eval_rootPoly_at y (R i)).symm)
    exact ⟨t,ht.1,ht.2,by simpa only [Polynomial.deriv] using hzero⟩
  choose c hcL hcR hcr using hex
  have hcmono : StrictMono c := by
    intro i j hij
    have hRL : R i ≤ L j := by
      change i.val+1 ≤ j.val
      change i.val<j.val at hij
      omega
    exact (hcR i).trans ((hy.monotone hRL).trans_lt (hcL j))
  have hci (i : Fin (n-1)) : a < c i ∧ c i < b :=
    ⟨(hyinside (L i)).1.trans (hcL i), (hcR i).trans (hyinside (R i)).2⟩
  have hsign (i : Fin (n-1)) :
      0 < (-1:ℝ)^(n-1-i.val)*(rootPoly y).eval (c i) :=
    rootPoly_gap_sign y hy i (hcL i) (hcR i)
  have hcomplete (t : ℝ) (ht : (rootPoly y).derivative.eval t = 0) :
      ∃ i, t = c i := by
    by_contra H
    push_neg at H
    let f : Option (Fin (n-1)) → ℝ := fun z => z.elim t c
    have hf : Function.Injective f := by
      intro u v huv
      cases u with
      | none =>
        cases v with
        | none => rfl
        | some j => exact False.elim (H j huv)
      | some i =>
        cases v with
        | none => exact False.elim (H i huv.symm)
        | some j => exact congrArg some (hcmono.injective huv)
    have hev : ∀ i, (rootPoly y).derivative.eval (f i)=0 := by
      intro i
      cases i with
      | none => exact ht
      | some j => exact hcr j
    have hdle := (Polynomial.natDegree_derivative_le (rootPoly y))
    rw [rootPoly_degree] at hdle
    have hdlt : (rootPoly y).derivative.natDegree < Fintype.card (Option (Fin (n-1))) := by
      rw [Fintype.card_option,Fintype.card_fin]
      omega
    have hzero := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (rootPoly y).derivative hf hev hdlt
    have hne : (rootPoly y).derivative ≠ 0 := by
      apply Polynomial.derivative_ne_zero.mpr
      rw [rootPoly_degree]
      omega
    exact hne hzero
  refine ⟨c,hcmono,hci,?_,?_,?_⟩
  · simpa only [hpoly] using hcr
  · simpa only [hpoly] using hsign
  · simpa only [hpoly] using hcomplete

/-- Any interior point saturating the absolute bound is a critical point. -/
theorem abs_eval_one_derivative_zero (p : ℝ[X]) {a b t : ℝ}
    (hp : ∀ u ∈ Set.Icc a b, |p.eval u| ≤ 1)
    (hat : a<t) (htb : t<b) (ht : |p.eval t|=1) :
    p.derivative.eval t=0 := by
  have hnhds : Set.Icc a b ∈ nhds t := Icc_mem_nhds hat htb
  have he : p.eval t=1 ∨ p.eval t= -1 := by
    by_cases h : 0≤p.eval t
    · left
      simpa [abs_of_nonneg h] using ht
    · right
      rw [abs_of_neg (lt_of_not_ge h)] at ht
      linarith
  rcases he with he|he
  · have hmax : IsMaxOn (fun u : ℝ => p.eval u) (Set.Icc a b) t := by
      rw [isMaxOn_iff]
      intro u hu
      rw [he]
      exact (le_abs_self _).trans (hp u hu)
    simpa only [Polynomial.deriv] using (hmax.isLocalMax hnhds).deriv_eq_zero
  · have hmin : IsMinOn (fun u : ℝ => p.eval u) (Set.Icc a b) t := by
      rw [isMinOn_iff]
      intro u hu
      have hz := (neg_le_abs (p.eval u)).trans (hp u hu)
      rw [he]
      linarith
    simpa only [Polynomial.deriv] using (hmin.isLocalMin hnhds).deriv_eq_zero

end Erdos1976Centroid
