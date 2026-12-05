module
public import ES1976GapRandomCount

@[expose] public section
noncomputable section

/-! Destroying one forbidden rectangle per erased edge, and identifying copies in the
bipartite graph with rectangles. All cards are cards of actual finite sets. -/

open scoped SimpleGraph
open Finset

namespace ErdosSimonovits1976

private theorem mem_badRects_iff {m q s : ℕ} {E : Finset (Fin m × Fin q)}
    {AB : Finset (Fin m) × Finset (Fin q)} :
    AB ∈ badRects s E ↔ AB.1.card = s ∧ AB.2.card = s ∧
      AB.1.product AB.2 ⊆ E := by
  classical
  simp [badRects, and_assoc]

private theorem badRects_mono {m q s : ℕ} {E F : Finset (Fin m × Fin q)}
    (h : E ⊆ F) : badRects s E ⊆ badRects s F := by
  intro AB hAB
  obtain ⟨ha, hb, hsub⟩ := mem_badRects_iff.mp hAB
  exact mem_badRects_iff.mpr ⟨ha, hb, hsub.trans h⟩

/-- Alteration bound: delete one edge for each rectangle destroyed. -/
theorem erase_bad_rectangles {m q s : ℕ} (hs : 0 < s)
    (E : Finset (Fin m × Fin q)) :
    ∃ F : Finset (Fin m × Fin q), F ⊆ E ∧ badRects s F = ∅ ∧
      E.card ≤ F.card + (badRects s E).card := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases he : badRects s E = ∅
    · exact ⟨E, Subset.rfl, he, by simp [he]⟩
    · obtain ⟨AB, hAB⟩ := Finset.nonempty_iff_ne_empty.mpr he
      obtain ⟨ha, hb, hsub⟩ := mem_badRects_iff.mp hAB
      obtain ⟨a, ha'⟩ : AB.1.Nonempty := Finset.card_pos.mp (ha.symm ▸ hs)
      obtain ⟨b, hb'⟩ : AB.2.Nonempty := Finset.card_pos.mp (hb.symm ▸ hs)
      have hep : (a,b) ∈ E := hsub (Finset.mem_product.mpr ⟨ha', hb'⟩)
      let E' := E.erase (a,b)
      have hss : E' ⊂ E := Finset.erase_ssubset hep
      have hsub' : E' ⊆ E := Finset.erase_subset _ _
      have hno : AB ∉ badRects s E' := by
        intro hab'
        have hcontra : (a,b) ∈ E' :=
          (mem_badRects_iff.mp hab').2.2 (Finset.mem_product.mpr ⟨ha',hb'⟩)
        exact (Finset.notMem_erase _ _) hcontra
      have hrectss : badRects s E' ⊂ badRects s E := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨badRects_mono hsub', ?_⟩
        intro heq
        exact hno (heq.symm ▸ hAB)
      obtain ⟨F,hFE,hF,hcard⟩ := ih E' hss
      have hecard : E'.card + 1 = E.card := Finset.card_erase_add_one hep
      have hrectcard : (badRects s E').card < (badRects s E).card :=
        Finset.card_lt_card hrectss
      exact ⟨F,hFE.trans hsub',hF,by omega⟩

/-- If an all-cross-adjacent pair of injections is present, with the first side
mapped into the left class, their coordinate images give an actual rectangle. -/
private theorem rect_of_oriented_maps {m q s : ℕ} (i₀ : Fin s)
    (E : Finset (Fin m × Fin q))
    (u v : Fin s → Fin m ⊕ Fin q)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hadj : ∀ i j, (crossGraph E).Adj (u i) (v j))
    (a₀ : Fin m) (ha₀ : u i₀ = Sum.inl a₀) :
    (badRects s E).Nonempty := by
  classical
  have hvr (j : Fin s) : ∃ b : Fin q, v j = Sum.inr b := by
    have h := hadj i₀ j
    rw [ha₀] at h
    cases hj : v j with
    | inl a => simp [hj, crossGraph] at h
    | inr b => exact ⟨b,rfl⟩
  let g (j : Fin s) : Fin q := Classical.choose (hvr j)
  have hg (j : Fin s) : v j = Sum.inr (g j) := Classical.choose_spec (hvr j)
  have hul (i : Fin s) : ∃ a : Fin m, u i = Sum.inl a := by
    have h := hadj i i₀
    rw [hg i₀] at h
    cases hi : u i with
    | inl a => exact ⟨a,rfl⟩
    | inr b => simp [hi,crossGraph] at h
  let f (i : Fin s) : Fin m := Classical.choose (hul i)
  have hf (i : Fin s) : u i = Sum.inl (f i) := Classical.choose_spec (hul i)
  have hfinj : Function.Injective f := by
    intro i j hij
    apply hu
    rw [hf i,hf j,hij]
  have hginj : Function.Injective g := by
    intro i j hij
    apply hv
    rw [hg i,hg j,hij]
  let A := Finset.univ.image f
  let B := Finset.univ.image g
  have hA : A.card = s := by
    change (Finset.univ.image f).card = s
    rw [Finset.card_image_of_injective _ hfinj]
    simp
  have hB : B.card = s := by
    change (Finset.univ.image g).card = s
    rw [Finset.card_image_of_injective _ hginj]
    simp
  refine ⟨(A,B),mem_badRects_iff.mpr ⟨hA,hB,?_⟩⟩
  intro ab hab
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ha
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hb
  have h := hadj i j
  rw [hf i,hg j,hi,hj] at h
  simpa [crossGraph] using h

/-- Actual complete bipartite copy freedom, in the ordinary non-induced sense. -/
theorem crossGraph_free_of_no_rectangles {m q s : ℕ} (hs : 0 < s)
    (E : Finset (Fin m × Fin q)) (hE : badRects s E = ∅) :
    (KB s s).Free (crossGraph E) := by
  classical
  rintro ⟨F⟩
  let i₀ : Fin s := ⟨0,hs⟩
  let u (i : Fin s) := F (Sum.inl i)
  let v (i : Fin s) := F (Sum.inr i)
  have hu : Function.Injective u := by
    intro i j hij
    exact Sum.inl.inj (F.injective hij)
  have hv : Function.Injective v := by
    intro i j hij
    exact Sum.inr.inj (F.injective hij)
  have hadj (i j : Fin s) : (crossGraph E).Adj (u i) (v j) := by
    apply F.toHom.map_adj
    simp [KB,completeBipartiteGraph]
  have hb : (badRects s E).Nonempty := by
    cases hi : u i₀ with
    | inl a => exact rect_of_oriented_maps i₀ E u v hu hv hadj a hi
    | inr b =>
      have hh := hadj i₀ i₀
      rw [hi] at hh
      cases hj : v i₀ with
      | inl a =>
        exact rect_of_oriented_maps i₀ E v u hv hu (fun i j => (hadj j i).symm) a hj
      | inr c => simp [hj,crossGraph] at hh
  simp [hE] at hb

end ErdosSimonovits1976
