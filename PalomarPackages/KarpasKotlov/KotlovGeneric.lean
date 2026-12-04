module

public import KotlovWords
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Choose

@[expose] public section

/-! Finite simultaneous genericity over the rationals. We explicitly construct
a one-variable polynomial path through the coordinate-permutation tests for
every component anchor, and an explicit nonzero diagonal determinant minor. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Finset
open scoped BigOperators Polynomial Matrix
namespace KotlovOrientation
variable {n k : ℕ}
noncomputable section

def node (G : Finset (Vertex n)) (x : G) : ℚ :=
  ((Fintype.equivFin G x).val : ℚ)

theorem node_inj (G : Finset (Vertex n)) : Function.Injective (node G) := by
  intro x y h
  apply (Fintype.equivFin G).injective
  apply Fin.ext
  change ((Fintype.equivFin G x).val : ℚ) = ((Fintype.equivFin G y).val : ℚ) at h
  exact_mod_cast h

def lag (G : Finset (Vertex n)) (x : G) : ℚ[X] :=
  ∏ y ∈ (univ.erase x), (Polynomial.X - Polynomial.C (node G y))

theorem lag_self (G : Finset (Vertex n)) (x : G) :
    (lag G x).eval (node G x) ≠ 0 := by
  rw [lag,Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro y hy
  simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_ne_zero]
  exact fun h => (mem_erase.mp hy).1 ((node_inj G h).symm)

theorem lag_other (G : Finset (Vertex n)) {x y : G} (h : x ≠ y) :
    (lag G y).eval (node G x) = 0 := by
  rw [lag,Polynomial.eval_prod]
  apply Finset.prod_eq_zero (mem_erase.mpr ⟨h,mem_univ _⟩)
  simp

def coeff (G : Finset (Vertex n)) (a : G → Fin k ↪ Fin n)
    (j : Fin k) (i : Fin n) : ℚ[X] :=
  ∑ x : G, if i = a x j then lag G x else 0

theorem coeff_at (G : Finset (Vertex n)) (a : G → Fin k ↪ Fin n) (x : G)
    (j : Fin k) (i : Fin n) :
    (coeff G a j i).eval (node G x) =
      if i = a x j then (lag G x).eval (node G x) else 0 := by
  change (Polynomial.evalRingHom (node G x)) (coeff G a j i) = _
  rw [coeff,map_sum,Finset.sum_eq_single x]
  · by_cases h : i = a x j <;> simp [h,Polynomial.coe_evalRingHom]
  · intro y _ hy
    by_cases h : i = a y j
    · simp only [h,ite_eq_left,Polynomial.coe_evalRingHom]
      exact lag_other G (Ne.symm hy)
    · simp [h]
  · simp

def minor {R : Type*} [CommRing R] (C : Finset (Vertex n))
    (v : Fin k → Fin n → R) (I : C → Finset (Fin k)) (y : C → Vertex n) :
    Matrix C C R :=
  fun u x => word R v (I u) (delta R x.val) (y u)

theorem minor_map {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    (C : Finset (Vertex n)) (v : Fin k → Fin n → R)
    (I : C → Finset (Fin k)) (y : C → Vertex n) :
    f.mapMatrix (minor C v I y) =
      minor C (fun j i => f (v j i)) I y := by
  ext u x
  change f (word R v (I u) (delta R x.val) (y u)) =
    word T (fun j i => f (v j i)) (I u) (delta T x.val) (y u)
  have h := map_word f v (I u) (delta R x.val)
  rw [map_delta f] at h
  exact congrFun h (y u)

/-- At a missing direction's chosen coordinate permutations, each chosen
outside word-coordinate is exactly a nonzero multiple of its own column. -/
theorem minor_special_det (C : Finset (Vertex n)) (a : Fin k ↪ Fin n)
    (I : C → Finset (Fin k)) (c : ℚ) (hc : c ≠ 0) :
    (minor C (fun j i => if i = a j then c else 0) I
      (fun u => flipSet ((I u).map a) u.val)).det ≠ 0 := by
  classical
  let M := minor C (fun j i => if i = a j then c else 0) I
      (fun u => flipSet ((I u).map a) u.val)
  have hentry (u x : C) :
      ∃ s : ℚ, s ≠ 0 ∧ M u x = s * delta ℚ x.val u.val := by
    obtain ⟨s,hs,he⟩ := word_special a c hc (I u) (delta ℚ x.val)
      (flipSet ((I u).map a) u.val)
    refine ⟨s,hs,?_⟩
    simpa [M,minor] using he
  have hdiag : M = Matrix.diagonal (fun u => M u u) := by
    ext u x
    by_cases hu : u = x
    · subst x
      simp
    · have hne : u.val ≠ x.val := fun h => hu (Subtype.ext h)
      obtain ⟨s,_,he⟩ := hentry u x
      rw [he,Matrix.diagonal_apply_ne _ hu]
      simp [delta,hne]
  have hval (u : C) : M u u ≠ 0 := by
    obtain ⟨s,hs,he⟩ := hentry u u
    simpa [he,delta] using hs
  change M.det ≠ 0
  rw [hdiag,Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun u _ => hval u)

theorem minor_rigid (C : Finset (Vertex n)) (v : Fin k→Fin n→ℚ)
    (I : C → Finset (Fin k)) (y : C → Vertex n)
    (hout : ∀ u : C, y u ∉ C)
    (hd : (minor C v I y).det ≠ 0)
    (w : Vec ℚ n) (hw : Supported C w)
    (hall : ∀ T : Finset (Fin k), Supported C (word ℚ v T w)) :
    w = 0 := by
  classical
  let u : C → ℚ := fun x => w x
  have he : extend C u = w := extend_restrict hw
  have hlin : (minor C v I y) *ᵥ u = 0 := by
    funext x
    have hz := hall (I x) (y x) (hout x)
    rw [← he,extend_basis] at hz
    change (∑ z : C, (minor C v I y) x z * u z) = 0
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hz
    simpa [minor,mul_comm] using hz
  have hu : u = 0 := Matrix.eq_zero_of_mulVec_eq_zero hd hlin
  rw [← he,hu]
  funext x
  by_cases hx : x∈C <;> simp [extend,hx]

/-- Common rational weights rule out a nonzero all-word-supported vector
in every actual ordinary component that misses some direction. -/
theorem generic_weights (G : Finset (Vertex n))
    (a : G → Fin k ↪ Fin n)
    (hbad : ∀ x : G, ¬HasDirection (component G x.val) (a x)) :
    ∃ v : Fin k→Fin n→ℚ, ∀ x : G, ∀ w : Vec ℚ n,
      Supported (component G x.val) w →
      (∀ I : Finset (Fin k), Supported (component G x.val) (word ℚ v I w)) →
      w = 0 := by
  classical
  have hb (x : G) (u : component G x.val) :
      ∃ I : Finset (Fin k), flipSet (I.map (a x)) u.val ∉ component G x.val := by
    by_contra h
    apply hbad x
    refine ⟨u.val,?_⟩
    intro I
    by_contra hn
    exact h ⟨I,hn⟩
  choose I hI using hb
  let Y (x : G) (u : component G x.val) := flipSet ((I x u).map (a x)) u.val
  let P (x : G) : ℚ[X] := (minor (component G x.val) (coeff G a) (I x) (Y x)).det
  have hP (x : G) : P x ≠ 0 := by
    have ht := minor_special_det (component G x.val) (a x) (I x)
      ((lag G x).eval (node G x)) (lag_self G x)
    have hcoeff : (fun j i => (coeff G a j i).eval (node G x)) =
      (fun j i => if i = a x j then (lag G x).eval (node G x) else 0) := by
      funext j i
      exact coeff_at G a x j i
    have hdet : (P x).eval (node G x) ≠ 0 := by
      change (Polynomial.evalRingHom (node G x))
        (minor (component G x.val) (coeff G a) (I x) (Y x)).det ≠ 0
      rw [RingHom.map_det,minor_map]
      change (minor (component G x.val)
        (fun j i => (coeff G a j i).eval (node G x)) (I x) (Y x)).det ≠ 0
      rw [hcoeff]
      exact ht
    intro hz
    exact hdet (by simp [hz])
  let Q : ℚ[X] := ∏ x : G, P x
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun x _ => hP x)
  obtain ⟨t,ht⟩ : ∃ t : ℚ, Q.eval t ≠ 0 := by
    by_contra h
    apply hQ
    apply Polynomial.zero_of_eval_zero
    intro t
    by_contra hn
    exact h ⟨t,hn⟩
  have hdet (x : G) : (P x).eval t ≠ 0 := by
    change (∏ x : G, P x).eval t ≠ 0 at ht
    rw [Polynomial.eval_prod] at ht
    exact Finset.prod_ne_zero_iff.mp ht x (mem_univ _)
  let v : Fin k→Fin n→ℚ := fun j i => (coeff G a j i).eval t
  refine ⟨v,?_⟩
  intro x w hw hall
  have hdx := hdet x
  change (Polynomial.evalRingHom t)
    (minor (component G x.val) (coeff G a) (I x) (Y x)).det ≠ 0 at hdx
  rw [RingHom.map_det,minor_map] at hdx
  exact minor_rigid (component G x.val) v (I x) (Y x) (hI x) hdx w hw hall

end
end KotlovOrientation
