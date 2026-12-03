import JoinImageCoreWF
open scoped BigOperators
noncomputable section
namespace FranklJoinImage
variable {V : Type} [DecidableEq V]
def UpperIn (G U : Finset (Finset V)) : Prop :=
  U ⊆ G ∧ ∀ A ∈ U, ∀ C ∈ G, A ⊆ C → C ∈ U

def joinProd (U W : Finset (Finset V)) : Finset (Finset V) :=
  (U ×ˢ W).image fun ab => ab.1 ∪ ab.2

theorem mem_joinProd {U W : Finset (Finset V)} {X : Finset V} :
    X ∈ joinProd U W ↔ ∃ A ∈ U, ∃ B ∈ W, A∪B=X := by
  simp only [joinProd,Finset.mem_image,Finset.mem_product]
  constructor
  · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,h⟩; exact ⟨a,ha,b,hb,h⟩
  · rintro ⟨a,ha,b,hb,h⟩; exact ⟨(a,b),⟨ha,hb⟩,h⟩

theorem upper_mask_uc (H : Finset (Finset V)) (hH : FranklWeighted.UnionClosed H)
    (B : Finset V) (U : Finset (Finset V)) (hU : UpperIn (maskImage H B) U) :
    FranklWeighted.UnionClosed U := by
  intro A ha C hc
  have h := union_maskImage hH (hU.1 ha) (hU.1 hc)
  rw [Finset.union_self] at h
  exact hU.2 A ha _ h Finset.subset_union_left

/-- The actual cross-fibre union, not a numerical proxy, lies in an image of
the first upper fibre. -/
theorem upper_join_subset (H : Finset (Finset V)) (hH : FranklWeighted.UnionClosed H)
    (A B : Finset V) (U W : Finset (Finset V))
    (hU : UpperIn (maskImage H A) U) (hW : W ⊆ maskImage H B) :
    joinProd U W ⊆ U.image (fun X => X ∪ B) := by
  intro X hx
  obtain ⟨x,hxx,y,hy,rfl⟩ := mem_joinProd.mp hx
  obtain ⟨a,ha,rfl⟩ := mem_maskImage.mp (hU.1 hxx)
  obtain ⟨b,hb,rfl⟩ := mem_maskImage.mp (hW hy)
  let z := (a∪b)∪A
  have hz : z ∈ maskImage H A := mem_maskImage.mpr ⟨_,hH _ ha _ hb,rfl⟩
  have hzU : z ∈ U := by
    apply hU.2 _ hxx _ hz
    intro i hi
    simp only [Finset.mem_union] at hi
    change i ∈ (a∪b)∪A
    simp only [Finset.mem_union]
    tauto
  refine Finset.mem_image.mpr ⟨z,hzU,?_⟩
  ext i
  simp only [z,Finset.mem_union]
  tauto

theorem upper_join_rank (H : Finset (Finset V)) (hH : FranklWeighted.UnionClosed H)
    (A B : Finset V) (U W : Finset (Finset V))
    (hU : UpperIn (maskImage H A) U) (hW : W ⊆ maskImage H B) :
    (joinProd U W).card ≤ U.card :=
  (Finset.card_le_card (upper_join_subset H hH A B U W hU hW)).trans Finset.card_image_le

theorem join_mask_subset (H : Finset (Finset V)) (hH : FranklWeighted.UnionClosed H)
    (A B : Finset V) (U W : Finset (Finset V))
    (hU : U ⊆ maskImage H A) (hW : W ⊆ maskImage H B) :
    joinProd U W ⊆ maskImage H (A∪B) := by
  intro X hx
  obtain ⟨x,hxx,y,hy,rfl⟩ := mem_joinProd.mp hx
  exact union_maskImage hH (hU hxx) (hW hy)

theorem joinProd_assoc (A B C : Finset (Finset V)) :
    joinProd (joinProd A B) C = joinProd A (joinProd B C) := by
  ext X
  constructor
  · intro hx
    obtain ⟨a,ha,c,hc,rfl⟩ := mem_joinProd.mp hx
    obtain ⟨a,hav,b,hb,rfl⟩ := mem_joinProd.mp ha
    exact mem_joinProd.mpr ⟨a,hav,b∪c,mem_joinProd.mpr ⟨b,hb,c,hc,rfl⟩,(Finset.union_assoc _ _ _).symm⟩
  · intro hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_joinProd.mp hx
    obtain ⟨b,hbv,c,hc,rfl⟩ := mem_joinProd.mp hb
    exact mem_joinProd.mpr ⟨a∪b,mem_joinProd.mpr ⟨a,ha,b,hbv,rfl⟩,c,hc,Finset.union_assoc _ _ _⟩

#print axioms upper_mask_uc
#print axioms upper_join_subset
#print axioms upper_join_rank
#print axioms join_mask_subset
#print axioms joinProd_assoc
end FranklJoinImage
