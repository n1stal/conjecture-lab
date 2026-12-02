module
public import RankBridge
public import IsoRank
@[expose] public section
namespace BoninTutte
open Finset Matroid Set
noncomputable section
theorem noniso : ¬isoRanks M0 M1 := by
  rintro ⟨e,he⟩
  let C:Finset E := {0,1,2}
  let B:=C.map e.symm.toEmbedding
  have hB:B.map e.toEmbedding=C:=by
    ext i
    simp [B]
  have hIso:∀D:Finset E,fastRank0 D=fastRank1 (D.map e.toEmbedding):=by
    intro D
    rw [←rank0_exact,←rank1_exact]
    exact iso_finrank M0 M1 matroid0_path.1 matroid1_path.1 e he D
  have hC:certSimpleFlat fastRank1 C:=certYes1
  apply certNo0 B
  refine ⟨?_,?_,?_,?_⟩
  · change (C.map e.symm.toEmbedding).card=3; rw [Finset.card_map];exact hC.1
  · rw [hIso,hB];exact hC.2.1
  · intro f hf
    rw [hIso,Finset.map_erase,hB]
    have hf':e f∈C:=by rw [←hB];exact Finset.mem_map.mpr ⟨f,hf,rfl⟩
    exact hC.2.2.1 (e f) hf'
  · intro f hf
    rw [hIso,Finset.map_insert,hB]
    have hf':e f∉C:=by
      intro h
      rw [←hB] at h
      obtain ⟨g,hg,heq⟩:=Finset.mem_map.mp h
      exact hf (e.injective heq ▸ hg)
    exact hC.2.2.2 (e f) hf'
#print axioms noniso
end
end BoninTutte
