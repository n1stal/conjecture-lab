module

public import BrandtBoundary
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Logic.Equiv.Prod

@[expose] public section

namespace BrandtBoundary

abbrev FamilyVertices (t : ℕ) := Fin 6 ⊕ (Fin 3 × Fin t)

def projection {t : ℕ} : FamilyVertices t → Fin 9
  | Sum.inl u => ⟨u.val, by omega⟩
  | Sum.inr (j,_) => ⟨6+j.val, by omega⟩

def family (t : ℕ) : SimpleGraph (FamilyVertices t) := witness.comap projection

instance (t : ℕ) : DecidableRel (family t).Adj :=
  fun u v => inferInstanceAs (Decidable (witness.Adj (projection u) (projection v)))

theorem projection_surjective {t : ℕ} (ht : 0 < t) : Function.Surjective (@projection t) := by
  intro v
  by_cases h : v.val < 6
  · exact ⟨Sum.inl ⟨v.val,h⟩, Fin.ext rfl⟩
  · refine ⟨Sum.inr (⟨v.val-6, by omega⟩,⟨0,ht⟩), ?_⟩
    apply Fin.ext
    change 6 + (v.val - 6) = v.val
    omega

theorem family_cliqueFree (t : ℕ) : (family t).CliqueFree 3 := by
  intro s hs
  obtain ⟨u,v,w,huv,huw,hvw,_⟩ := SimpleGraph.is3Clique_iff.mp hs
  exact no_triangle (projection u) (projection v) (projection w) ⟨huv,huw,hvw⟩

theorem witness_has_neighbor : ∀ u : Fin 9, ∃ v : Fin 9, witness.Adj u v := by decide

theorem family_maximal {t : ℕ} (ht : 0 < t) :
    Maximal (fun H : SimpleGraph (FamilyVertices t) => H.CliqueFree 3) (family t) := by
  refine ⟨family_cliqueFree t, ?_⟩
  intro H hH hle u v huv
  by_contra hno
  have hn : ¬witness.Adj (projection u) (projection v) := hno
  have hCommon : ∃ a, witness.Adj (projection u) a ∧ witness.Adj (projection v) a := by
    by_cases he : projection u = projection v
    · obtain ⟨a,ha⟩ := witness_has_neighbor (projection u)
      exact ⟨a,ha,he ▸ ha⟩
    · exact nonedge_has_common_neighbor _ _ he hn
  obtain ⟨a,ha,hb⟩ := hCommon
  obtain ⟨w,hw⟩ := projection_surjective ht a
  have huw : (family t).Adj u w := by change witness.Adj _ _; rwa [hw]
  have hvw : (family t).Adj v w := by change witness.Adj _ _; rwa [hw]
  exact hH {u,v,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv,hle huw,hle hvw⟩)

abbrev cycleEmbed (w : Fin 6) : Fin 9 := ⟨w.val, by omega⟩
abbrev extraEmbed (w : Fin 3) : Fin 9 := ⟨6+w.val, by omega⟩

private theorem degree_formula (t : ℕ) (u : FamilyVertices t) :
    (family t).degree u =
      Fintype.card {w : Fin 6 // witness.Adj (projection u) (cycleEmbed w)} +
      Fintype.card {w : Fin 3 // witness.Adj (projection u) (extraEmbed w)} * t := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  change Fintype.card {w : FamilyVertices t // witness.Adj (projection u) (projection w)} = _
  rw [Fintype.card_congr (Equiv.subtypeSum)]
  rw [Fintype.card_sum]
  let e : {w : Fin 3 × Fin t // witness.Adj (projection u) (extraEmbed w.1)} ≃
      ({w : Fin 3 // witness.Adj (projection u) (extraEmbed w)} × Fin t) := {
    toFun := fun w => (⟨w.1.1,w.2⟩,w.1.2)
    invFun := fun w => ⟨(w.1.1,w.2),w.1.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  change _ + Fintype.card {w : Fin 3 × Fin t // witness.Adj (projection u) (extraEmbed w.1)} = _
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
  rfl

theorem cycle_count : ∀ u : Fin 9,
    Fintype.card {w : Fin 6 // witness.Adj u (cycleEmbed w)} = 2 := by decide

theorem extra_count : ∀ u : Fin 9,
    Fintype.card {w : Fin 3 // witness.Adj u (extraEmbed w)} = if u.val = 6 then 2 else 1 := by decide

theorem family_degrees (t : ℕ) (u : FamilyVertices t) :
    (family t).degree u = if (projection u).val = 6 then 2 + 2*t else 2+t := by
  rw [degree_formula, cycle_count, extra_count]
  split <;> simp_all

theorem family_card (t : ℕ) : Fintype.card (FamilyVertices t) = 3*(t+2) := by
  simp [FamilyVertices, Fintype.card_sum, Fintype.card_prod]
  omega

theorem family_min_degree (t : ℕ) (u : FamilyVertices t) :
    Fintype.card (FamilyVertices t) ≤ 3*(family t).degree u := by
  rw [family_card, family_degrees]
  split <;> omega

theorem family_high_degree {t : ℕ} (ht : 0 < t) :
    ∃ u : FamilyVertices t, Fintype.card (FamilyVertices t) < 3*(family t).degree u := by
  refine ⟨Sum.inr (0,⟨0,ht⟩), ?_⟩
  rw [family_card, family_degrees]
  change 3*(t+2) < 3*(if 6 = 6 then 2+2*t else 2+t)
  simp
  omega

theorem family_two_cycle_neighbors (t : ℕ) (u : FamilyVertices t) :
    (Finset.univ.filter (fun w : Fin 6 => (family t).Adj u (Sum.inl w))).card = 2 := by
  exact two_cycle_neighbors (projection u)

/-- If a twin-free graph is a template for a blow-up of this family,
it must have the same order as the original nine-vertex witness. -/
theorem family_twinfree_base_card {t : ℕ} (ht : 0 < t)
    {β : Type*} [Fintype β] {H : SimpleGraph β}
    (htwin : ∀ u v : β, (∀ w : β, H.Adj u w ↔ H.Adj v w) → u = v)
    (h : IsBlowup (family t) H) : Fintype.card β = 9 := by
  classical
  obtain ⟨f,hs,hAdj⟩ := h
  let s : Fin 9 → FamilyVertices t := fun v => Classical.choose (projection_surjective ht v)
  have hsec : ∀ v : Fin 9, projection (s v) = v :=
    fun v => Classical.choose_spec (projection_surjective ht v)
  have heq : ∀ u v : FamilyVertices t, projection u = projection v → f u = f v := by
    intro u v huv
    apply htwin
    intro w
    obtain ⟨z,rfl⟩ := hs w
    rw [← hAdj, ← hAdj]
    change witness.Adj (projection u) (projection z) ↔ witness.Adj (projection v) (projection z)
    rw [huv]
  apply blowup_base_card (H := H)
  refine ⟨f ∘ s, ?_, ?_⟩
  · intro y
    obtain ⟨w,rfl⟩ := hs y
    refine ⟨projection w, ?_⟩
    exact heq _ _ (hsec _)
  · intro u v
    change witness.Adj u v ↔ H.Adj (f (s u)) (f (s v))
    rw [← hAdj]
    change witness.Adj u v ↔ witness.Adj (projection (s u)) (projection (s v))
    rw [hsec, hsec]

theorem family_not_andrasfai_blowup {t : ℕ} (ht : 0 < t)
    (k : ℕ) (_hk : 1 ≤ k) (H : SimpleGraph (Fin (3*k-1)))
    (htwin : ∀ u v, (∀ w, H.Adj u w ↔ H.Adj v w) → u = v) :
    ¬ IsBlowup (family t) H := by
  intro h
  have hc := family_twinfree_base_card ht htwin h
  rw [Fintype.card_fin] at hc
  omega

theorem family_not_vega_blowup {t : ℕ} (ht : 0 < t)
    (i m n : ℕ) (hi : 2 ≤ i) (hm : m ≤ 1) (hn : n ≤ 1)
    (H : SimpleGraph (Fin (3*i+7-m-n)))
    (htwin : ∀ u v, (∀ w, H.Adj u w ↔ H.Adj v w) → u = v) :
    ¬ IsBlowup (family t) H := by
  intro h
  have hc := family_twinfree_base_card ht htwin h
  rw [Fintype.card_fin] at hc
  omega

/-- For each multiple of three at least nine, there is a maximal
triangle-free graph at the degree boundary, not a blow-up of any
twin-free template of Andrásfai or Vega order. -/
theorem family_witness (t : ℕ) (ht : 0 < t) :
    ∃ G : SimpleGraph (FamilyVertices t), ∃ _inst : DecidableRel G.Adj,
      Maximal (fun H : SimpleGraph (FamilyVertices t) => H.CliqueFree 3) G ∧
      Fintype.card (FamilyVertices t) = 3*(t+2) ∧
      (∀ v, Fintype.card (FamilyVertices t) ≤ 3*G.degree v) ∧
      (∃ v, Fintype.card (FamilyVertices t) < 3*G.degree v) ∧
      (∀ k, 1 ≤ k → ∀ H : SimpleGraph (Fin (3*k-1)),
        (∀ u v, (∀ w, H.Adj u w ↔ H.Adj v w) → u = v) → ¬ IsBlowup G H) ∧
      (∀ i m n, 2 ≤ i → m ≤ 1 → n ≤ 1 →
        ∀ H : SimpleGraph (Fin (3*i+7-m-n)),
        (∀ u v, (∀ w, H.Adj u w ↔ H.Adj v w) → u = v) → ¬ IsBlowup G H) :=
  ⟨family t, inferInstance, family_maximal ht, family_card t,
    family_min_degree t, family_high_degree ht, family_not_andrasfai_blowup ht,
    family_not_vega_blowup ht⟩

#print axioms family_witness
#print axioms family_twinfree_base_card
#print axioms family_not_andrasfai_blowup
#print axioms family_not_vega_blowup
#print axioms family_maximal
#print axioms family_min_degree
#print axioms family_high_degree
#print axioms family_two_cycle_neighbors
end BrandtBoundary
