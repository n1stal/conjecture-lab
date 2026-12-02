module
public import CapeMinor
public import Mathlib.Data.Sym.Card

open scoped BigOperators
@[expose] public section
namespace CapeZemel
noncomputable section

open Equiv
abbrev Pair (n : ℕ) := Sym2 (Column n)

def pairEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Pair n) where
  toFun := Sym2.map (colEquiv σ)
  invFun := Sym2.map (colEquiv σ).symm
  left_inv P := by simp [Sym2.map_map]
  right_inv P := by simp [Sym2.map_map]

def productMinor {n : ℕ} : Pair n → Poly n :=
  Sym2.lift ⟨fun U V => minor U * minor V, fun _ _ => mul_comm _ _⟩

@[simp] theorem productMinor_pair {n : ℕ} (U V : Column n) :
    productMinor s(U,V) = minor U * minor V := rfl

def minorUnit {n : ℕ} (σ : Equiv.Perm (Fin n)) (U : Column n) : ℚˣ :=
  (rename_minor σ U).choose

theorem minorUnit_spec {n : ℕ} (σ : Equiv.Perm (Fin n)) (U : Column n) :
    matrixRename σ (minor U) = (minorUnit σ U : ℚ) • minor (colEquiv σ U) :=
  (rename_minor σ U).choose_spec

def pairUnit {n : ℕ} (σ : Equiv.Perm (Fin n)) : Pair n → ℚˣ :=
  Sym2.lift ⟨fun U V => minorUnit σ U * minorUnit σ V, fun _ _ => mul_comm _ _⟩

theorem productMinor_switch {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : Pair n) :
    (matrixRename σ).toLinearEquiv (productMinor P) =
      (pairUnit σ P : ℚ) • productMinor (pairEquiv σ P) := by
  induction P using Sym2.ind with
  | _ U V =>
    change matrixRename σ (minor U * minor V) =
      (↑(minorUnit σ U * minorUnit σ V) : ℚ) •
        (minor (colEquiv σ U) * minor (colEquiv σ V))
    rw [map_mul, minorUnit_spec, minorUnit_spec]
    simp [Algebra.smul_def, mul_mul_mul_comm]

def weight {n : ℕ} : Pair n → Fin n → ℕ :=
  Sym2.lift ⟨fun U V i => (if i ∈ U then 1 else 0) + (if i ∈ V then 1 else 0),
    by intro U V; ext i; exact add_comm _ _⟩

@[simp] theorem weight_pair {n : ℕ} (U V : Column n) (i : Fin n) :
    weight s(U,V) i = (if i ∈ U then 1 else 0) + (if i ∈ V then 1 else 0) := rfl

def shape {n : ℕ} (P : Pair n) (k l : ℕ) : Prop :=
  ∃ U V : Column n, P = s(U,V) ∧ U.card = k ∧ V.card = l

def wPrefix {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) : Column n :=
  (Finset.univ.filter (fun i => i.val < k)).map w.toEmbedding

def columnAllowed {n : ℕ} (w : Equiv.Perm (Fin n)) (U : Column n) : Prop :=
  ∀ t : Fin n, ((wPrefix w U.card).filter (fun x => x ≤ t)).card ≤
    (U.filter (fun x => x ≤ t)).card

def allowed {n : ℕ} (w : Equiv.Perm (Fin n)) (P : Pair n) : Prop :=
  ∀ U ∈ P, columnAllowed w U

def permitted {n : ℕ} (w : Equiv.Perm (Fin n)) (k l : ℕ) (η : Fin n → ℕ) :
    Finset (Pair n) := by
  classical
  exact Finset.univ.filter (fun P => shape P k l ∧ weight P = η ∧ allowed w P)

def quadraticRelationRank {n : ℕ} (w : Equiv.Perm (Fin n)) (k l : ℕ)
    (η : Fin n → ℕ) : ℕ :=
  projectionRank productMinor (permitted w k l η)

theorem weight_no_upper_only {n : ℕ} {P : Pair n} {i j : Fin n}
    (h : weight P i < weight P j) {U : Column n} (hU : U ∈ P) :
    i ∈ U → j ∈ U := by
  induction P using Sym2.ind with
  | _ A B =>
    rw [Sym2.mem_iff] at hU
    simp only [weight_pair] at h
    rcases hU with rfl | rfl
    all_goals
      intro hi
      by_contra hj
      split_ifs at h <;> omega

theorem col_swap_mem {n : ℕ} (i j x : Fin n) (U : Column n) :
    x ∈ colEquiv (Equiv.swap i j) U ↔ Equiv.swap i j x ∈ U := by
  simp [colEquiv]

theorem col_swap_both {n : ℕ} {i j : Fin n} (U : Column n)
    (hi : i ∈ U) (hj : j ∈ U) : colEquiv (Equiv.swap i j) U = U := by
  ext x
  rw [col_swap_mem]
  by_cases hxi : x = i
  · subst x; simp [hi,hj]
  by_cases hxj : x = j
  · subst x; simp [hi,hj]
  simp [Equiv.swap_apply_of_ne_of_ne hxi hxj]

theorem col_swap_allowed {n : ℕ} {w : Equiv.Perm (Fin n)} {i j : Fin n}
    (hij : i < j) (U : Column n) (hU : columnAllowed w U)
    (hmove : i ∈ U → j ∈ U) :
    columnAllowed w (colEquiv (Equiv.swap i j) U) := by
  by_cases hi : i ∈ U
  · rwa [col_swap_both U hi (hmove hi)]
  intro t
  rw [← colCard (Equiv.swap i j) U]
  apply (hU t).trans
  rw [← Finset.card_map (f := (Equiv.swap i j).toEmbedding) (s := U.filter (fun x => x ≤ t))]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  simp only [Finset.mem_filter] at hy ⊢
  refine ⟨by simp [colEquiv,hy.1], ?_⟩
  have hyi : y ≠ i := by intro h; subst y; exact hi hy.1
  by_cases hyj : y = j
  · subst y
    simpa using (le_of_lt hij).trans hy.2
  simpa [Equiv.swap_apply_of_ne_of_ne hyi hyj] using hy.2

theorem pair_switch_permitted {n : ℕ} {w : Equiv.Perm (Fin n)}
    {k l : ℕ} {η : Fin n → ℕ} {i j : Fin n}
    (hij : i < j) (hη : η i < η j) {P : Pair n}
    (hP : P ∈ permitted w k l η) :
    pairEquiv (Equiv.swap i j) P ∈ permitted w k l (η ∘ Equiv.swap i j) := by
  simp only [permitted, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
  obtain ⟨⟨U,V,rfl,hk,hl⟩,hw,ha⟩ := hP
  let σ := Equiv.swap i j
  refine ⟨⟨colEquiv σ U, colEquiv σ V, rfl, (colCard σ U).symm.trans hk,
    (colCard σ V).symm.trans hl⟩, ?_, ?_⟩
  · ext x
    change weight s(colEquiv σ U,colEquiv σ V) x = η (σ x)
    rw [← hw]
    simp [weight_pair, col_swap_mem, σ]
  · intro Z hZ
    change Z ∈ s(colEquiv σ U,colEquiv σ V) at hZ
    rw [Sym2.mem_iff] at hZ
    rcases hZ with rfl | rfl
    all_goals
      apply col_swap_allowed hij _ (ha _ (by simp))
      apply weight_no_upper_only (P := s(U,V))
      · rw [hw]; exact hη
      · simp

/-- The full, all-dimensions projected Plücker relation-rank monotonicity.  In
quadratic degree it implies Cape–Zemel Conjecture 6.2 via the standard
monomial theorem (source-identity bridge not part of this theorem). -/
theorem quadraticRelationRank_mono {n : ℕ} (w : Equiv.Perm (Fin n))
    (k l : ℕ) (η : Fin n → ℕ) (i j : Fin n)
    (hij : i < j) (hη : η i < η j) :
    quadraticRelationRank w k l η ≤
      quadraticRelationRank w k l (η ∘ Equiv.swap i j) := by
  apply projectionRank_mono_switch productMinor productMinor _ _
    (pairEquiv (Equiv.swap i j)) (pairUnit (Equiv.swap i j))
    (matrixRename (Equiv.swap i j)).toLinearEquiv
  · exact productMinor_switch _
  · intro P hP
    exact pair_switch_permitted hij hη hP

end
end CapeZemel
#print axioms CapeZemel.quadraticRelationRank_mono
