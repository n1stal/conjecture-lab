module
public import EG1979HarmonicBase
import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section
namespace ErdosGraham1979
open Finset
open scoped BigOperators Classical

/-- The finite dual anchors have even 3-adic valuation and all three
of their multiples lie in the positive prefix. -/
private def anchors (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (N/3)).filter (fun n => n∈evenThree)

private theorem mem_anchors {N x : ℕ} :
    x∈anchors N ↔ 0<x ∧ x≤N/3 ∧ x∈evenThree := by
  classical
  simp only [anchors,Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hlo,hhi⟩,he⟩
    exact ⟨by omega,hhi,he⟩
  · rintro ⟨hlo,hhi,he⟩
    exact ⟨⟨by omega,hhi⟩,he⟩

private def anchorCharge (A : Set ℕ) (j x : ℕ) : ℝ := by
  classical
  exact if j*x∈A then 0 else (x:ℝ)⁻¹/3

private def vertexCharge (A : Set ℕ) (N j n : ℕ) : ℝ := by
  classical
  exact if n∈(anchors N).image (fun x => j*x) ∧ n∉A then
    (j:ℝ)/(3*(n:ℝ)) else 0

/-- Every anchor is hit by the complement, so the three charges dominate
its positive reciprocal weight. -/
private theorem anchor_hit {A : Set ℕ} (hA : TripleFree A) {x : ℕ} (hx:0<x) :
    (x:ℝ)⁻¹/3 ≤ anchorCharge A 1 x + anchorCharge A 2 x + anchorCharge A 3 x := by
  classical
  have hw : 0≤(x:ℝ)⁻¹/3 := by positivity
  have h := hA x hx
  by_cases h1:x∈A <;> by_cases h2:2*x∈A <;> by_cases h3:3*x∈A
  all_goals simp only [anchorCharge,one_mul,h1,h2,h3,ite_true,ite_false]
  all_goals first | exact (h ⟨h1,h2,h3⟩).elim | linarith only [hw]

/-- Reindex one multiplier's anchor charges as loads on actual vertices. -/
private theorem charge_reindex (A : Set ℕ) (N j : ℕ) (hj:0<j) (hj3:j≤3) :
    ∑ x ∈ anchors N, anchorCharge A j x =
      ∑ n ∈ Finset.Icc 1 N, vertexCharge A N j n := by
  classical
  let F := anchors N
  let f : ℕ→ℕ := fun x => j*x
  have hf : Function.Injective f := by
    intro x y he
    exact Nat.eq_of_mul_eq_mul_left hj he
  have hsub : F.image f ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hxp,hxN,_⟩ := mem_anchors.mp hx
    rw [Finset.mem_Icc]
    change 1≤j*x ∧ j*x≤N
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hj.ne' hxp.ne')
    · calc
        j*x ≤ 3*x := Nat.mul_le_mul_right x hj3
        _ ≤ N := by omega
  change (∑ x ∈ F, anchorCharge A j x) = _
  calc
    _ = ∑ n ∈ F.image f, vertexCharge A N j n := by
      rw [Finset.sum_image hf.injOn]
      apply Finset.sum_congr rfl
      intro x hx
      have hxp : 0<x := (mem_anchors.mp hx).1
      have hmem : f x∈F.image f := Finset.mem_image.mpr ⟨x,hx,rfl⟩
      have hm : j*x∈(anchors N).image (fun y => j*y) := hmem
      have hxR : (x:ℝ)≠0 := by exact_mod_cast hxp.ne'
      have hjR : (j:ℝ)≠0 := by exact_mod_cast hj.ne'
      by_cases ha : j*x∈A
      · simp [anchorCharge,vertexCharge,f,hm,ha]
      · simp only [anchorCharge,vertexCharge,f,hm,ha,not_false_eq_true,and_true,ite_true,ite_false]
        push_cast
        field_simp [hxR,hjR]
    _ = _ := Finset.sum_subset hsub (fun n _ hn => by
      have hn' : n∉(anchors N).image (fun x => j*x) := hn
      simp [vertexCharge,hn'])

private theorem one_image_even {N n : ℕ}
    (h:n∈(anchors N).image (fun x => 1*x)) : n∈evenThree := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
  simpa only [one_mul] using (mem_anchors.mp hx).2.2

private theorem two_image_even {N n : ℕ}
    (h:n∈(anchors N).image (fun x => 2*x)) : n∈evenThree := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hp,_,he⟩ := mem_anchors.mp hx
  exact (evenThree_double_iff hp).2 he

private theorem three_image_not_even {N n : ℕ}
    (h:n∈(anchors N).image (fun x => 3*x)) : n∉evenThree := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hp,_,he⟩ := mem_anchors.mp hx
  intro ht
  exact (evenThree_triple_iff hp).1 ht he

private theorem charge_nonneg_bound (A : Set ℕ) (N j : ℕ) {n : ℕ} (hn:0<n) :
    vertexCharge A N j n ≤ (j:ℝ)/(3*(n:ℝ)) := by
  classical
  unfold vertexCharge
  split_ifs
  · exact le_rfl
  · positivity

/-- An even-valuation vertex can receive only x and 2x anchor loads;
an odd-valuation vertex only 3x anchor loads. In either case the total
is at most its actual reciprocal weight, and zero on A. -/
private theorem vertex_load (A : Set ℕ) (N : ℕ) {n : ℕ} (hn:0<n) :
    vertexCharge A N 1 n + vertexCharge A N 2 n + vertexCharge A N 3 n ≤
      (if n∈Aᶜ then (n:ℝ)⁻¹ else 0) := by
  classical
  by_cases ha : n∈A
  · simp [vertexCharge,ha]
  · have hp : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    have h1 := charge_nonneg_bound A N 1 hn
    have h2 := charge_nonneg_bound A N 2 hn
    have h3 := charge_nonneg_bound A N 3 hn
    have hadd : (1:ℝ)/(3*(n:ℝ)) + 2/(3*(n:ℝ)) = (n:ℝ)⁻¹ := by
      field_simp [hp]
      ring
    have hthird : (3:ℝ)/(3*(n:ℝ)) = (n:ℝ)⁻¹ := by
      field_simp [hp]
    push_cast at h1 h2 h3
    simp only [Set.mem_compl_iff,ha,not_false_eq_true,ite_true]
    by_cases he : n∈evenThree
    · have hnot : n∉(anchors N).image (fun x => 3*x) :=
        fun h => three_image_not_even h he
      have hz : vertexCharge A N 3 n=0 := by simp [vertexCharge,hnot]
      rw [hz,add_zero]
      calc
        _ ≤ (1:ℝ)/(3*(n:ℝ)) + 2/(3*(n:ℝ)) := add_le_add h1 h2
        _ = _ := hadd
    · have hn1 : n∉(anchors N).image (fun x => 1*x) := fun h => he (one_image_even h)
      have hn2 : n∉(anchors N).image (fun x => 2*x) := fun h => he (two_image_even h)
      have hz1 : vertexCharge A N 1 n=0 := by
        unfold vertexCharge
        rw [ite_eq_right (fun h => hn1 h.1)]
      have hz2 : vertexCharge A N 2 n=0 := by simp [vertexCharge,hn2]
      rw [hz1,hz2,zero_add,zero_add,← hthird]
      exact h3

/-- Literal finite harmonic dual inequality for every native triple-free
set A. No density assumption on A or its valuation classes. -/
theorem mass_dual_bound {A : Set ℕ} (hA : TripleFree A) (N : ℕ) :
    mass evenThree (N/3)/3 ≤ mass Aᶜ N := by
  classical
  have ha : mass evenThree (N/3)/3 = ∑ x ∈ anchors N,(x:ℝ)⁻¹/3 := by
    unfold mass anchors
    rw [← Finset.sum_filter, Finset.sum_div]
  rw [ha]
  calc
    _ ≤ ∑ x ∈ anchors N, (anchorCharge A 1 x + anchorCharge A 2 x + anchorCharge A 3 x) :=
      Finset.sum_le_sum (fun x hx => anchor_hit hA (mem_anchors.mp hx).1)
    _ = ∑ n ∈ Finset.Icc 1 N, (vertexCharge A N 1 n + vertexCharge A N 2 n + vertexCharge A N 3 n) := by
      simp only [Finset.sum_add_distrib]
      rw [charge_reindex A N 1 (by decide) (by decide),
        charge_reindex A N 2 (by decide) (by decide),
        charge_reindex A N 3 (by decide) (by decide)]
    _ ≤ mass Aᶜ N := by
      unfold mass
      apply Finset.sum_le_sum
      intro n hn
      have hv := vertex_load A N (n:=n)
        (lt_of_lt_of_le (by decide : 0<(1:ℕ)) (Finset.mem_Icc.mp hn).1)
      by_cases hmem : n∈Aᶜ
      · simpa only [ite_eq_left hmem] using hv
      · simpa only [ite_eq_right hmem] using hv

end ErdosGraham1979
