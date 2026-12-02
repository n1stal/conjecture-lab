module
public import AnchorMarginals
public import AnchorIso
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E E':Type*}[Fintype E][DecidableEq E][Fintype E'][DecidableEq E']

theorem reconstruct_small_classes (M:Matroid E)(M':Matroid E')
    (hM:M.E=Set.univ)(hM':M'.E=Set.univ)
    (he:genusTutte M (reconGenus (coreClasses M).card)=genusTutte M' (reconGenus (coreClasses M).card)) :
    ∃e:E≃E',M.mapEquiv e=M' := by
  obtain ⟨s,a,a',hl,hc,h⟩:=common_anchors M M' hM hM' he
  exact anchor_rank_iso M M' hM hM' a a' hl hc h

#print axioms reconstruct_small_classes
end
end GenusTutteStep
