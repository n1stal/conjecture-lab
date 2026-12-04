module

public import KotlovGeneric
public import KotlovConfinement
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.Choose

@[expose] public section

/-! Full original Karpas (MathOverflow, 2017), first conjecture, on actual
Boolean vertices and ordinary edge-connected components. No assertion of
the stronger facet-connected second conjecture. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Finset
open scoped BigOperators
namespace KotlovOrientation
variable {n k : ℕ}
noncomputable section

abbrev Mask (k : ℕ) := {I : Finset (Fin k) // I ≠ ∅}

theorem card_mask (k : ℕ) : Fintype.card (Mask k) = 2^k-1 := by
  change Fintype.card {I : Finset (Fin k) // ¬ I = ∅} = 2^k-1
  rw [Fintype.card_subtype_compl (fun I : Finset (Fin k) => I = ∅),
    Fintype.card_finset,Fintype.card_fin,Fintype.card_subtype_eq]

def monitor (S G : Finset (Vertex n)) (v : Fin k→Fin n→ℚ) :
    (G→ℚ) →ₗ[ℚ] ((Mask k × S) → ℚ) where
  toFun := fun w p => word ℚ v p.1.val (extend G w) p.2.val
  map_add' := by
    intro u w
    funext p
    change word ℚ v p.1.val (extendLin G (u+w)) p.2.val =
      word ℚ v p.1.val (extendLin G u) p.2.val +
      word ℚ v p.1.val (extendLin G w) p.2.val
    simp only [map_add,Pi.add_apply]
  map_smul' := by
    intro c w
    funext p
    change word ℚ v p.1.val (extendLin G (c • w)) p.2.val =
      c • word ℚ v p.1.val (extendLin G w) p.2.val
    simp only [map_smul,Pi.smul_apply]

theorem all_word_vector (S : Finset (Vertex n))
    (v : Fin k→Fin n→ℚ)
    (hdim : (2^k-1)*S.card < Sᶜ.card) :
    ∃ w : Vec ℚ n, w ≠ 0 ∧
      ∀ I : Finset (Fin k), Supported Sᶜ (word ℚ v I w) := by
  classical
  let G := Sᶜ
  let L := monitor S G v
  obtain ⟨u,hun,hu⟩ : ∃ u : G→ℚ, u ≠ 0 ∧ L u = 0 := by
    by_contra h
    have hinj : Function.Injective L := (injective_iff_map_eq_zero L).mpr (by
      intro u hu
      by_contra hn
      exact h ⟨u,hn,hu⟩)
    have hc := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod,card_mask,Fintype.card_coe,Fintype.card_coe] at hc
    exact (not_le_of_gt hdim) hc
  let w := extend G u
  have hwn : w ≠ 0 := by
    intro h
    apply hun
    funext x
    have hx := congrFun h x.val
    simpa [w] using hx
  refine ⟨w,hwn,?_⟩
  intro I
  by_cases hI : I = ∅
  · subst I
    simpa using extend_support G u
  · intro x hx
    have hS : x∈S := by simpa using hx
    let p : Mask k × S := (⟨I,hI⟩,⟨x,hS⟩)
    have hp := congrFun hu p
    exact hp

theorem oriented_dimension (S : Finset (Vertex n)) (hk : k≤n)
    (hS : S.card < 2^(n-k)) :
    (2^k-1)*S.card < Sᶜ.card := by
  have hpow : 2^k * 2^(n-k) = 2^n := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  have hpos : 0 < 2^k := Nat.pow_pos (by decide)
  have hmul := Nat.mul_lt_mul_of_pos_left hS hpos
  rw [hpow] at hmul
  have hsplit : (2^k-1)*S.card+S.card = 2^k*S.card := by
    calc
      _ = ((2^k-1)+1)*S.card := by rw [Nat.add_mul,one_mul]
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤2^k)]
  have hcard := Finset.card_compl_add_card S
  rw [card_vertex] at hcard
  omega

/-- A single genuine ordinary connected component has every k-coordinate
orientation. The theorem also permits k=0 and k=n (the question uses 1≤k<n). -/
theorem all_orientations_embedding (S : Finset (Vertex n)) (hk : k≤n)
    (hS : S.card < 2^(n-k)) :
    ∃ x∈Sᶜ, ∀ a : Fin k ↪ Fin n, HasDirection (component Sᶜ x) a := by
  classical
  let G := Sᶜ
  by_contra h
  have hbad (x : G) : ∃ a : Fin k ↪ Fin n,
      ¬HasDirection (component G x.val) a := by
    by_contra ha
    apply h
    refine ⟨x.val,x.property,?_⟩
    intro a
    by_contra hn
    exact ha ⟨a,hn⟩
  choose a ha using hbad
  obtain ⟨v,hv⟩ := generic_weights G a ha
  obtain ⟨w,hwn,hall⟩ := all_word_vector S v (oriented_dimension S hk hS)
  apply hwn
  funext y
  change w y = 0
  by_cases hy : y∈G
  · let x : G := ⟨y,hy⟩
    have hc (I : Finset (Fin k)) :
        Supported (component G y) (word ℚ v I (cut (component G y) w)) := by
      rw [word_confine G y v w hall]
      exact cut_supported _ _
    have hz := hv x (cut (component G y) w) (cut_supported _ _) hc
    have hy' := congrFun hz y
    simpa [cut,anchor_mem hy] using hy'
  · have hs0 := hall ∅
    rw [word_empty] at hs0
    exact hs0 y hy

/-- Literal first conjecture of Ilan Karpas, MathOverflow 285963,
13 November 2017: all distinct k-coordinate sets in one component. -/
theorem karpas_first_kotlov_generalization (n k : ℕ)
    (hn : k<n) (hk : 1≤k) (S : Finset (Vertex n))
    (hS : S.card < 2^(n-k)) :
    ∃ x∈Sᶜ, ∀ J : Finset (Fin n), J.card=k →
      ∃ z : Vertex n, ∀ I : Finset (Fin n), I⊆J →
        flipSet I z ∈ component Sᶜ x := by
  obtain ⟨x,hx,hall⟩ := all_orientations_embedding S hn.le hS
  exact ⟨x,hx,direction_as_set _ hall⟩

#print axioms karpas_first_kotlov_generalization
#print axioms all_orientations_embedding

end
end KotlovOrientation
