module
public import SSCycleAtoms
@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

noncomputable def cycleHeavy {n:ℕ} (F:Finset (Graph n)) : Finset (Graph n) :=
  F.filter fun G=>∃ k:ℕ,3≤(cycleAtomsAt G k).card

/-- All heavy rows have distinct unordered triples of actual cycle atoms.
No cycles on the full n-vertex host are enumerated: the actual atoms of
the participating rows inject into edges of that host. -/
theorem cycle_heavy_bound {n:ℕ} {F:Finset (Graph n)}
    (hD:∀G∈F,DegTwo G)
    (hC:∀G∈F,∀H∈F,G≠H→CycleCovered (G∩H))
    (hL:∀G∈F,∀H∈F,G≠H→∀k:ℕ,(cycleAtomsAt (G∩H) k).card≤2) :
    (cycleHeavy F).card≤(n*n)^3 :=by
  classical
  let A:=cycleHeavy F
  let U:=F.biUnion cycleAtoms
  have ex (G:A) : ∃ (k:ℕ) (T:Finset (Graph n)), T⊆cycleAtomsAt G.val k ∧ T.card=3 :=by
    obtain ⟨k,hk⟩:=(mem_filter.mp G.2).2
    obtain ⟨T,hT,ht⟩:=exists_subset_card_eq hk
    exact ⟨k,T,hT,ht⟩
  let len (G:A):=(ex G).choose
  let f (G:A):=(ex G).choose_spec.choose
  have hsub (G:A) : f G⊆cycleAtomsAt G.val (len G) :=(ex G).choose_spec.choose_spec.1
  have hc (G:A) : (f G).card=3 :=(ex G).choose_spec.choose_spec.2
  have hU (G:A) : f G⊆U :=by
    intro X hX
    have h:=mem_cycleAtomsAt.mp (hsub G hX)
    exact mem_biUnion.mpr ⟨G.val,(mem_filter.mp G.2).1,mem_cycleAtoms.mpr ⟨h.1,h.2.1⟩⟩
  let g:A→U.powersetCard 3:=fun G=>⟨f G,mem_powersetCard.mpr ⟨hU G,hc G⟩⟩
  have hi:Function.Injective g:=by
    rintro G H hh
    apply Subtype.ext
    by_contra he
    have heq : f G=f H:=congrArg Subtype.val hh
    have hs:f G⊆cycleAtomsAt (G.val∩H.val) (len G):=by
      intro X hX
      obtain ⟨hG,hreg,hcard⟩:=mem_cycleAtomsAt.mp (hsub G hX)
      have hH:=(mem_cycleAtomsAt.mp (hsub H (heq ▸ hX))).1
      exact mem_cycleAtomsAt.mpr ⟨subset_inter hG hH,hreg,hcard⟩
    have hbound:=hL _ (mem_filter.mp G.2).1 _ (mem_filter.mp H.2).1 he (len G)
    have hc':=card_le_card hs
    rw [hc] at hc'
    omega
  have hm:=Fintype.card_le_of_injective g hi
  simp only [Fintype.card_coe,card_powersetCard] at hm
  exact hm.trans ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (all_cycle_atoms_card hD hC) 3))

/-- A retained row has at most two components of each length. -/
theorem cycle_light_width {n:ℕ} {F:Finset (Graph n)} {G:Graph n}
    (hG:G∈F\cycleHeavy F) (k:ℕ) : (cycleAtomsAt G k).card≤2 :=by
  by_contra! hh
  have h:=mem_sdiff.mp hG
  exact h.2 (mem_filter.mpr ⟨h.1,k,hh⟩)

end SSGraphIntersections
#print axioms SSGraphIntersections.cycle_heavy_bound
