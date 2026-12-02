module
public import Mass
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace DouaiVariance
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {J : Type*}

def dotZ {d : Nat} (x y : Fin d → ℤ) : ℤ := ∑ k, x k * y k

omit [DecidableEq I] in
theorem dot_combo {d : Nat} (u : I → Fin d → ℤ) (c : I → ℝ) (v : Fin d → ℤ) :
    ∑ i, c i * (dotZ (u i) v : ℝ) =
      ∑ k, (∑ i, c i * (u i k : ℝ)) * (v k : ℝ) := by
  simp only [dotZ,Int.cast_sum,Int.cast_mul,mul_sum,sum_mul]
  rw [sum_comm]
  congr 1
  ext k
  congr 1
  ext i
  ring

omit [DecidableEq I] in
/-- Primitive facet normals need not survive antipodal cancellation as a
full-dimensional set. The vertex inequalities and strict separation of
nonzero lattice normals still give the uniqueness certificate. -/
theorem strictUnique_of_vertices {d : Nat}
    (u : I → Fin d → ℤ) (x : J → Fin d → ℤ) (w : I → ℝ)
    (hs : ∑ i, w i = 1)
    (hbal : ∀ k, (∑ i, w i * (u i k : ℝ)) = 0)
    (hfacet : ∀ i j, dotZ (u i) (x j) ≤ 1)
    (hsep : ∀ z : Fin d → ℤ, z ≠ 0 → ∃ j, 0 < dotZ z (x j)) :
    StrictUnique u := by
  classical
  intro c hcp hcs z hz
  by_contra hnz
  obtain ⟨j,hj⟩ := hsep z hnz
  have hdot : (∑ i, c i * (dotZ (u i) (x j) : ℝ)) =
      (dotZ z (x j) : ℝ) := by
    rw [dot_combo]
    simp only [hz,dotZ,Int.cast_sum,Int.cast_mul]
  have hab : (1:ℝ) ≤ (dotZ z (x j) : ℝ) := by
    exact_mod_cast (show 1 ≤ dotZ z (x j) by omega)
  have hle : ∀ i, c i * (dotZ (u i) (x j) : ℝ) ≤ c i := by
    intro i
    have h : (dotZ (u i) (x j) : ℝ) ≤ 1 := by exact_mod_cast hfacet i j
    simpa using mul_le_mul_of_nonneg_left h (hcp i).le
  have hall : ∀ i, dotZ (u i) (x j) = 1 := by
    intro i
    by_contra hh
    have hlt : dotZ (u i) (x j) < 1 := lt_of_le_of_ne (hfacet i j) hh
    have hi : (dotZ (u i) (x j) : ℝ) < 1 := by exact_mod_cast hlt
    have hstrict := mul_lt_mul_of_pos_left hi (hcp i)
    have hadd := sum_lt_sum (s:=univ) (fun i _ => hle i)
      ⟨i,mem_univ i,by simpa using hstrict⟩
    linarith
  have hw0 : (∑ i, w i * (dotZ (u i) (x j) : ℝ)) = 0 := by
    rw [dot_combo]
    simp [hbal]
  simp [hall,hs] at hw0

theorem variance_lower_bound_vertices {d : Nat}
    (u : I → Fin d → ℤ) (x : J → Fin d → ℤ) (w : I → ℝ)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hu : ∀ i, u i ≠ 0)
    (hnoopp : ∀ i j, i ≠ j → u i ≠ -u j)
    (hbal : ∀ k, (∑ i, w i * (u i k : ℝ)) = 0)
    (hfacet : ∀ i j, dotZ (u i) (x j) ≤ 1)
    (hsep : ∀ z : Fin d → ℤ, z ≠ 0 → ∃ j, 0 < dotZ z (x j))
    (t r : ℝ) (ht : 0 ≤ t ∧ t ≤ 1)
    (hr : 1-t^2*(∑ i, (w i)^2) ≤ 12*r) :
    (11/216 : ℝ) ≤ r :=
  variance_lower_bound u w hw hs hu hnoopp hbal
    (strictUnique_of_vertices u x w hs hbal hfacet hsep) t r ht hr

#print axioms strictUnique_of_vertices
#print axioms variance_lower_bound_vertices
end DouaiVariance
