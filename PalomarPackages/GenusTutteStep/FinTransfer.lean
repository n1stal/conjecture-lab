module
public import Relabel
public import ProfileBridge
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E E':Type*} [Fintype E][DecidableEq E][Fintype E'][DecidableEq E']

theorem map_ground_full (M:Matroid E)(hM:M.E=Set.univ)(e:E≃E') :
    (M.mapEquiv e).E=Set.univ := by
  rw [Matroid.mapEquiv_ground_eq,hM,Set.image_univ]
  exact e.surjective.range_eq

theorem map_rank (M:Matroid E)(e:E≃E') :
    (M.mapEquiv e).eRank=M.eRank := by rw [Matroid.mapEquiv_eq_map,Matroid.eRank_map]

theorem map_rankN (M:Matroid E)(hM:M.E=Set.univ)(e:E≃E')(S:Finset E):
    rankN (M.mapEquiv e) (S.map e.toEmbedding)=rankN M S := by
  unfold rankN
  rw [Matroid.mapEquiv_eq_map,Finset.coe_map]
  exact congrArg ENat.toNat (M.eRk_map e.injective.injOn (by rw [hM]; exact Set.subset_univ _))

theorem map_genusProfile (M:Matroid E)(hM:M.E=Set.univ)(e:E≃E') {k:ℕ}(A:Tuple E k):
    genusProfile (M.mapEquiv e) (tupleEquiv e k A)=genusProfile M A := by
  funext t
  unfold genusProfile
  rw [testSet_equiv,card_map,map_rankN M hM]

theorem map_profileCount (M:Matroid E)(hM:M.E=Set.univ)(e:E≃E') (k:ℕ)(p:Test k→ℕ×ℕ):
    profileCount (M.mapEquiv e) k p=profileCount M k p := by
  rw [profileCount_filter,profileCount_filter]
  symm
  apply Finset.card_equiv (tupleEquiv e k)
  intro A
  simp [map_genusProfile M hM e]

theorem map_genusTutte (M:Matroid E)(hM:M.E=Set.univ)(e:E≃E') (k:ℕ):
    genusTutte (M.mapEquiv e) k=genusTutte M k := by
  apply genus_eq_of_profileCount (M.mapEquiv e) M M.eRank.toNat
  · rw [map_rank]
  · rfl
  · exact map_profileCount M hM e k

theorem pair_to_fin (M:Matroid E)(M':Matroid E')(hM:M.E=Set.univ)(hM':M'.E=Set.univ)
    (hc:Fintype.card E=Fintype.card E')(k:ℕ)
    (he:genusTutte M k=genusTutte M' k)(hne:genusTutte M (k+1)≠genusTutte M' (k+1)):
    ∃ N N':Matroid (Fin (Fintype.card E)),N.E=Set.univ∧N'.E=Set.univ∧
      genusTutte N k=genusTutte N' k∧ genusTutte N (k+1)≠genusTutte N' (k+1) := by
  let e:=Fintype.equivFin E
  let e':E'≃Fin (Fintype.card E):=Fintype.equivFinOfCardEq hc.symm
  refine ⟨M.mapEquiv e,M'.mapEquiv e',map_ground_full M hM e,map_ground_full M' hM' e',?_,?_⟩
  · rw [map_genusTutte M hM,map_genusTutte M' hM']
    exact he
  · rw [map_genusTutte M hM,map_genusTutte M' hM']
    exact hne

#print axioms map_genusTutte
#print axioms pair_to_fin
end
end GenusTutteStep
