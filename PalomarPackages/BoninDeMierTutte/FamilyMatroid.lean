module
public import BoninModel
@[expose] public section
namespace BoninTutte
open Matroid Set
noncomputable section
variable {n:ℕ}
abbrev U := Fin n
def SetBase (F:Finset (Finset (Fin n))) (B:Set (Fin n)) : Prop := ∃ A∈F, (A:Set (Fin n))=B

def ExchangeF (F:Finset (Finset (Fin n))) : Prop :=
  ∀ A∈F,∀ B∈F,∀ x∈A, x∉B → ∃ y∈B,y∉A ∧ insert y (A.erase x)∈F

theorem set_exchange (F:Finset (Finset (Fin n))) (h:ExchangeF F) :
    Matroid.ExchangeProperty (SetBase F) := by
  rintro X Y ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩ x hx
  obtain ⟨y,hyB,hyA,hF⟩:=h A hA B hB x hx.1 hx.2
  refine ⟨y,⟨hyB,hyA⟩,insert y (A.erase x),hF,?_⟩
  simp only [Finset.coe_insert,Finset.coe_erase]

def familyMatroid (F:Finset (Finset (Fin n))) (hn:F.Nonempty) (h:ExchangeF F) : Matroid (Fin n) :=
  Matroid.ofIsBaseOfFinite Set.finite_univ (SetBase F)
    (by obtain ⟨A,ha⟩:=hn; exact ⟨A,A,ha,rfl⟩)
    (set_exchange F h) (fun _ _=>Set.subset_univ _)

theorem family_ground (F:Finset (Finset (Fin n))) (hn:F.Nonempty) (h:ExchangeF F) :
    (familyMatroid F hn h).E=Set.univ := rfl

theorem family_base (F:Finset (Finset (Fin n))) (hn:F.Nonempty) (h:ExchangeF F) (B:Finset (Fin n)) :
    (familyMatroid F hn h).IsBase (B:Set (Fin n)) ↔ B∈F := by
  change SetBase F (B:Set (Fin n)) ↔ _
  constructor
  · rintro ⟨A,hA,hAB⟩
    rwa [Finset.coe_injective hAB] at hA
  · intro hB
    exact ⟨B,hB,rfl⟩

theorem family_indep (F:Finset (Finset (Fin n))) (hn:F.Nonempty) (h:ExchangeF F) (B:Finset (Fin n)) :
    (familyMatroid F hn h).Indep (B:Set (Fin n)) ↔ ∃ A∈F,B⊆A := by
  rw [Matroid.indep_iff]
  constructor
  · rintro ⟨C,⟨A,hA,rfl⟩,hBC⟩
    exact ⟨A,hA,Finset.coe_subset.mp hBC⟩
  · rintro ⟨A,hA,hBA⟩
    exact ⟨A,(family_base F hn h A).mpr hA,Finset.coe_subset.mpr hBA⟩

def familyRank (F:Finset (Finset (Fin n))) (B:Finset (Fin n)) : ℕ :=
  F.sup fun A=>(B∩A).card

theorem family_rank (F:Finset (Finset (Fin n))) (hn:F.Nonempty) (h:ExchangeF F) (B:Finset (Fin n)) :
    ((familyMatroid F hn h).eRk (B:Set (Fin n))).toNat=familyRank F B := by
  let M:=familyMatroid F hn h
  obtain ⟨I,hI⟩:=M.exists_isBasis (B:Set (Fin n)) (show (B:Set (Fin n))⊆M.E from by rw [family_ground]; exact Set.subset_univ _)
  let J:=I.toFinite.toFinset
  have hJ:(J:Set (Fin n))=I:=Set.Finite.coe_toFinset _
  have hR : (M.eRk (B:Set (Fin n))).toNat=J.card:=by
    rw [hI.eRk_eq_encard,I.toFinite.encard_eq_coe_toFinset_card,ENat.toNat_natCast]
  rw [hR]
  unfold familyRank
  apply le_antisymm
  · obtain ⟨C,hC,hIC⟩:=Matroid.indep_iff.mp hI.indep
    obtain ⟨A,hA,he⟩:=hC
    have hJA:J⊆A:=Finset.coe_subset.mp (by rw [hJ,he]; exact hIC)
    have hJB:J⊆B:=Finset.coe_subset.mp (by rw [hJ]; exact hI.subset)
    exact (Finset.card_le_card (Finset.subset_inter hJB hJA)).trans (Finset.le_sup (f:=fun A=>(B∩A).card) hA)
  · apply Finset.sup_le
    intro A hA
    have hInd:M.Indep ((B∩A:Finset (Fin n)):Set (Fin n)):=
      (family_indep F hn h _).mpr ⟨A,hA,Finset.inter_subset_right⟩
    have hle:=M.eRk_mono (Finset.coe_subset.mpr (Finset.inter_subset_left : B∩A⊆B))
    rw [hInd.eRk_eq_encard] at hle
    have hfinite : (M.eRk (B:Set (Fin n)))≠⊤ := by rw [hI.eRk_eq_encard,I.toFinite.encard_eq_coe_toFinset_card]; simp
    have hh:=ENat.toNat_le_toNat hle hfinite
    rw [hR] at hh
    change ((↑(B∩A):Set (Fin n))).ncard≤J.card at hh; simpa only [Set.ncard_coe_finset] using hh
#print axioms family_rank
end
end BoninTutte
