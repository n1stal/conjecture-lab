module
public import TDTripleMain

@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
variable {V:Type*} [LinearOrder V]

theorem td_half_degree_three (S:Finset V) (E:Finset (V×V))
    (hmin:∀v∈S,3≤deg S E v) :
    ∃D:Finset V, TD S E D ∧ 2*D.card≤S.card := by
  classical
  have hs (v:V) (hv:v∈S) : ∃H:Finset V,H⊆nbr S E v ∧ H.card=3 :=
    exists_subset_card_eq (hmin v hv)
  choose K hKsub hKcard using hs
  let H : V→Finset V := fun v => if hv:v∈S then K v hv else ∅
  have hHsub (v:V) (hv:v∈S) : H v⊆nbr S E v := by simpa [H,hv] using hKsub v hv
  have hHcard (v:V) (hv:v∈S) : (H v).card=3 := by simpa [H,hv] using hKcard v hv
  obtain ⟨D,hD,hhit,hcard⟩ := triple_cover S S H (fun v hv => (hHsub v hv).trans (filter_subset _ _)) hHcard
  refine ⟨D,⟨hD,?_⟩,by omega⟩
  intro v hv
  obtain ⟨u,hu,hH⟩ := hhit v hv
  exact ⟨u,hu,(mem_filter.mp (hHsub v hv hH)).2⟩

#print axioms td_half_degree_three
end TotalAnnihilation
