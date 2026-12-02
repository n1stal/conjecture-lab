module
public import AnchorGeometry
public import Mathlib.Data.Fintype.Perm
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E:Type*}[Fintype E][DecidableEq E] {m:ℕ}

def anchorEquiv (M:Matroid E)(s:Fin m→ℕ)(a:AnchorData M m s):Fin m≃↥(coreClasses M) :=
  Equiv.ofBijective (fun i=>⟨a.val i,by
    have ht:a.val i∈univ.image a.val:=mem_image_of_mem _ (mem_univ _)
    exact Eq.mp (congrArg (fun z=>a.val i∈z) a.property.2.1) ht⟩) (by
    constructor
    · intro i j h
      exact a.property.1 (congrArg Subtype.val h)
    · intro x
      have hx:x.val∈univ.image a.val := a.property.2.1.symm ▸ x.property
      obtain ⟨i,_,hi⟩:=mem_image.mp hx
      exact ⟨i,Subtype.ext hi⟩)

theorem anchor_card_le_factorial (M:Matroid E)(m:ℕ)(s:Fin m→ℕ):
    Nat.card (AnchorData M m s)≤m.factorial := by
  by_cases h:Nonempty (AnchorData M m s)
  · obtain ⟨a₀⟩:=h
    let e₀:=anchorEquiv M s a₀
    let f:AnchorData M m s→Equiv.Perm (Fin m):=fun a=>(anchorEquiv M s a).trans e₀.symm
    have hi:Function.Injective f:=by
      intro a b he
      apply Subtype.ext
      funext i
      have hh:=congrArg (fun p:Equiv.Perm (Fin m)=>p i) he
      change e₀.symm (anchorEquiv M s a i)=e₀.symm (anchorEquiv M s b i) at hh
      have h' := e₀.symm.injective hh
      simpa [anchorEquiv] using congrArg Subtype.val h'
    have hc:=Nat.card_le_card_of_injective f hi
    calc
      Nat.card (AnchorData M m s)≤Nat.card (Equiv.Perm (Fin m)):=hc
      _=m.factorial:=by rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
  · have hi:IsEmpty (AnchorData M m s):=not_nonempty_iff.mp h
    have hz:Nat.card (AnchorData M m s)=0:=by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_eq_zero_iff.mpr hi
    rw [hz]
    exact Nat.zero_le _

theorem anchor_data_exists (M:Matroid E):
    ∃s:Fin (coreClasses M).card→ℕ,Nonempty (AnchorData M (coreClasses M).card s) := by
  let e:Fin (coreClasses M).card≃↥(coreClasses M):=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (coreClasses M))).symm
  let A:Fin (coreClasses M).card→Finset E:=fun i=>(e i).val
  refine ⟨fun i=>(A i).card,⟨⟨A,?_,?_,fun _=>rfl⟩⟩⟩
  · intro i j hij
    exact e.injective (Subtype.ext hij)
  · ext S
    constructor
    · intro hS
      obtain ⟨i,_,hi⟩:=mem_image.mp hS
      exact hi ▸ (e i).property
    · intro hS
      obtain ⟨i,hi⟩:=e.surjective ⟨S,hS⟩
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩

theorem loopGroup_nat_card (M:Matroid E):
    (loopGroup M).card=Nat.card {e:E//M.IsLoop e} := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl

theorem coloopGroup_nat_card (M:Matroid E):
    (coloopGroup M).card=Nat.card {e:E//M.IsColoop e} := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl

end
end GenusTutteStep
