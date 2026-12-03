module
public import OrdinaryRankCore
public import InfiniteOrdinaryLift
@[expose] public section
namespace OrdinaryExcess
open InfiniteEquality ExcessSharp
open scoped BigOperators
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
theorem seed_dropV:dropV (shape 0) L0:=by
  classical
  intro v
  rcases v with i|(p|t)
  · let z:T→L0:=mergeSafe i i
    refine ⟨aw id (fun _=>i),bw id z,?_⟩
    intro x y hx hy
    cases x with
    | inl x =>
      cases y with
      | inl y=>exact (pass_aa _ _ _ _ _ _).mpr (idAA x y)
      | inr t=>exact (pass_ab _ _ _ _ _ _).mpr (fun h e=>h ((idAB _ (mergeSafe_tag i i)) x t e))
    | inr p =>
      cases y with
      | inl y =>
        have ne:y≠i:=by simpa[shape] using hy
        exact (pass_ea _ _ _ _ _ _).mpr (fun _=>ne.symm)
      | inr t=>exact (pass_eb _ _ _ _ _ _).mpr (mergeSafe_ne i i t).1.symm
  · let s:T:=fun _=>0
    refine ⟨aw id (tag s),bw id (choiceBlk p),?_⟩
    intro x y hx hy
    cases x with
    | inl i=>
      cases y with
      | inl j=>exact (pass_aa _ _ _ _ _ _).mpr (idAA i j)
      | inr t=>exact (pass_ab _ _ _ _ _ _).mpr (fun h e=>h ((idAB _ (fun t=>tag_mem t p)) i t e))
    | inr q=>
      have ne:q≠p:=by simpa[shape] using hx
      cases y with
      | inl j=>exact (pass_ea _ _ _ _ _ _).mpr (fun h e=>h ((idEA _ (tag_allowed s)) q j e))
      | inr t=>exact (pass_eb _ _ _ _ _ _).mpr (tag_cross s t ne)
  · refine ⟨aw id (tag t),bw id (blk t 0),?_⟩
    intro x y hx hy
    cases x with
    | inl i=>
      cases y with
      | inl j=>exact (pass_aa _ _ _ _ _ _).mpr (idAA i j)
      | inr s=>
        have ne:s≠t:=by simpa[shape] using hy
        apply (pass_ab _ _ _ _ _ _).mpr
        intro h e
        apply h
        change i=blk t 0 s at e
        rw[e]
        exact (blk_avoid t 0 s ne).1
    | inr p=>
      cases y with
      | inl j=>exact (pass_ea _ _ _ _ _ _).mpr (fun h e=>h ((idEA _ (tag_allowed t)) p j e))
      | inr s=>
        have ne:s≠t:=by simpa[shape] using hy
        exact (pass_eb _ _ _ _ _ _).mpr ((blk_avoid t 0 s ne).2 p)
theorem seed_dropA:dropA (shape 0) L0:=by
  intro x h;simp[shape] at h
theorem seed_dropB:dropB (shape 0) L0:=by
  classical
  intro y h;cases y with
  | inr t=>simp[shape] at h
  | inl i=>
    let z:T→L0:=mergeSafe i i
    refine ⟨aw id (fun _=>i),bw id z,?_⟩
    intro x y hy
    cases x with
    | inl x=>
      cases y with
      | inl y=>exact (pass_aa _ _ _ _ _ _).mpr (idAA x y)
      | inr t=>exact (pass_ab _ _ _ _ _ _).mpr (fun h e=>h ((idAB _ (mergeSafe_tag i i)) x t e))
    | inr p=>
      cases y with
      | inl y=>
        have ne:y≠i:=fun he=>hy (by subst y;rfl)
        exact (pass_ea _ _ _ _ _ _).mpr (fun _=>ne.symm)
      | inr t=>exact (pass_eb _ _ _ _ _ _).mpr (mergeSafe_ne i i t).1.symm
def extA:A0→Option L0:=fun x=>some (aw id (tag (fun _=>0)) x)
def extB:B0→Option L0:=fun y=>y.elim some (fun _=>none)
theorem seed_extended:extended (shape 0) L0:=by
  classical
  refine ⟨extA,extB,some 0,none,by simp,?_,?_,?_⟩
  · rintro ⟨x,y⟩
    cases x with
    | inl i=>
      cases y with
      | inl j=>
        by_cases ne:i=j
        · subst j;simp[shape,pass,w_aa,extA,extB,aw]
        · by_cases g:goes i j <;>simp[shape,pass,w_aa,extA,extB,aw,ne,g]
      | inr t=>by_cases h:inTag t i <;>simp[shape,pass,w_ab,extA,extB,aw,h]
    | inr p=>
      cases y with
      | inl j=>
        by_cases h:allowed p j
        · simp[shape,pass,w_ea,extA,extB,aw,h]
        · have ne:tag (n:=0) (fun _=>0) p≠j:=fun e=>h ⟨0,e⟩
          simp[shape,pass,w_ea,extA,extB,aw,h,ne]
      | inr t=>simp[shape,pass,w_eb,extA,extB,aw]
  · intro y h;cases y <;>simp[shape,extB] at *
  · intro x h;simp[extA]
theorem baseSeeds:Seeds (shape 0) L0:=⟨seed_dropV,seed_dropA,seed_dropB,seed_extended,impossible_anchor 0⟩
#print axioms baseSeeds
end
end OrdinaryExcess
