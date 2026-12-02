module
public import GroupTransfer
@[expose] public section
namespace DeterminantalKneser
open Set Finset Submodule
noncomputable section
set_option linter.unusedSectionVars false
variable {E G:Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G]

/-- A finite nonempty weight set always has finite stabilizer, even in an
infinite group; translate a fixed point of S injectively by the periods. -/
theorem any_stab_finite (S:Finset G)(hS:S.Nonempty):Finite (weightStab S):=by
  obtain ⟨s,hs⟩:=hS
  let f:weightStab S→(↑S:Set G):=fun g=>⟨g.val+s,(((any_period_mem S g).mp g.property) s).mp hs⟩
  apply Finite.of_injective f
  intro a b he
  apply Subtype.ext
  exact add_right_cancel (congrArg Subtype.val he)

/-- Sum over exactly the occupied quotient cosets, an alternate literal
source formulation when the quotient group is infinite. -/
def occupiedRankSum (M:Matroid E)(w:E→G)(H:AddSubgroup G):ℕ:=by
  classical
  exact ∑ q∈(Finset.univ:Finset E).image (QuotientAddGroup.mk' H∘w),
     (M.eRk {e:E | QuotientAddGroup.mk' H (w e)=q}).toNat

theorem activeRankSum_eq_occupied (M:Matroid E)(w:E→G)(H:AddSubgroup G):
    activeRankSum M w H=occupiedRankSum M w H:=by
  classical
  let q:=QuotientAddGroup.mk' H
  let A:Finset (G⧸H):=univ.image (q∘w)
  let C:G⧸H→Finset E:=fun a=>(Finset.univ:Finset E).filter fun e=>q (w e)=a
  have hClass:∀e:E,weightClass w H e=C (q (w e)):=by
    intro e;ext x
    simp [weightClass,C,q,QuotientAddGroup.eq]
    rw [show -w x+w e=-(w x-w e) by abel, H.neg_mem_iff]
  have hIm:activeClasses w H=A.image C:=by
    unfold activeClasses A
    rw [Finset.image_image]
    apply congrArg (fun f:E→Finset E=>(Finset.univ:Finset E).image f)
    funext e
    exact hClass e
  have hi:Set.InjOn C (A:Set (G⧸H)):=by
    intro a ha b hb he
    obtain ⟨e,_,rfl⟩:=Finset.mem_image.mp ha
    have hn:e∈C ((q∘w) e):=by simp [C]
    rw [he] at hn
    exact (Finset.mem_filter.mp hn).2
  unfold activeRankSum occupiedRankSum
  rw [hIm,Finset.sum_image (fun a ha b hb he=>hi ha hb he)]
  have hEq:∀a:G⧸H,(C a:Set E)={e:E|q (w e)=a}:=by intro a;ext e;simp [C]
  simp_rw [hEq]
  rfl

#print axioms any_stab_finite
#print axioms activeRankSum_eq_occupied
end
end DeterminantalKneser
