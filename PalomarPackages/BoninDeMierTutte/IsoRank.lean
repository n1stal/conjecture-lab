module
public import BoninModel
@[expose] public section
namespace BoninTutte
open Matroid Set Finset
noncomputable section
variable {n:ℕ}
theorem iso_rank_le (M N:Matroid (Fin n)) (hM:M.E=Set.univ) (e:Fin n≃Fin n)
    (h:∀ A:Set (Fin n),M.Indep A→N.Indep (e '' A)) (A:Set (Fin n)) :
    M.eRk A≤N.eRk (e '' A) := by
  obtain ⟨B,hB⟩:=M.exists_isBasis A (by rw [hM];exact Set.subset_univ _)
  have hI:=h B hB.indep
  have hle:=N.eRk_mono (Set.image_mono hB.subset : e '' B⊆e '' A)
  rw [hB.eRk_eq_encard,hI.eRk_eq_encard] at *
  simpa only [e.injective.injOn.encard_image] using hle

theorem iso_rank_eq (M N:Matroid (Fin n)) (hM:M.E=Set.univ)(hN:N.E=Set.univ) (e:Fin n≃Fin n)
    (h:∀ A:Set (Fin n),M.Indep A↔N.Indep (e '' A)) (A:Set (Fin n)) :
    M.eRk A=N.eRk (e '' A) := by
  have h1:=iso_rank_le M N hM e (fun X=>(h X).mp) A
  have h2:=iso_rank_le N M hN e.symm (fun X hX=>by
    apply (h (e.symm '' X)).mpr
    rw [Equiv.image_symm_eq_preimage,Set.image_preimage_eq X e.surjective]
    exact hX) (e '' A)
  rw [Equiv.image_symm_eq_preimage,Set.preimage_image_eq A e.injective] at h2
  exact le_antisymm h1 h2

theorem iso_finrank (M N:Matroid (Fin n)) (hM:M.E=Set.univ)(hN:N.E=Set.univ)(e:Fin n≃Fin n)
    (h:∀ A:Set (Fin n),M.Indep A↔N.Indep (e '' A)) (B:Finset (Fin n)) :
    (M.eRk (B:Set (Fin n))).toNat=(N.eRk ((B.map e.toEmbedding):Set (Fin n))).toNat := by
  rw [Finset.coe_map]
  exact congrArg ENat.toNat (iso_rank_eq M N hM hN e h _)
#print axioms iso_rank_eq
end
end BoninTutte
