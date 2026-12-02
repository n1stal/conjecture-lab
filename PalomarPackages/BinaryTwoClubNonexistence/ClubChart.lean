module
public import ClubModel
@[expose] public section
namespace BinaryTwoClub
open Module Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {K:Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K]

theorem club_card (U:Submodule (ZMod 2) (K×K)) :
    Nat.card U=2^finrank (ZMod 2) U := by
  let _ := Fintype.ofFinite U
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card]

theorem missing_line (n:ℕ)(U:Submodule (ZMod 2) (K×K))
    (hr:finrank (ZMod 2) U=n)(hcard:Fintype.card K=2^n) :
    ∃t:Option K, ∀p∈U,p∈(projectiveLine t:Submodule K (K×K)) → p=0 := by
  let f : U→Option K := fun p=>lineTag p.val
  let _ := Fintype.ofFinite U
  have hU:Fintype.card U=Fintype.card K := by
    rw [←Nat.card_eq_fintype_card,club_card,hr,hcard]
  have hn : ¬Function.Surjective f := by
    intro hs
    have h := Fintype.card_le_of_surjective f hs
    rw [Fintype.card_option,hU] at h
    omega
  unfold Function.Surjective at hn
  obtain ⟨t,ht⟩ := not_forall.mp hn
  refine ⟨t,?_⟩
  intro p hp hline
  by_contra hne
  exact ht ⟨⟨p,hp⟩,line_tag_unique p hne t hline⟩

def chart (t:Option K) : (K×K)≃ₗ[K](K×K) :=
  match t with
  | none => LinearEquiv.refl K _
  | some a =>
    {toFun := fun p=>(p.2-a*p.1,p.1)
     invFun := fun p=>(p.2,p.1+a*p.2)
     left_inv := by intro p; ext <;> simp
     right_inv := by intro p; ext <;> simp
     map_add' := by intro p q; ext <;> simp [mul_add]; ring
     map_smul' := by intro k p; ext <;> simp [smul_eq_mul]; ring}

theorem chart_fst_zero (t:Option K)(p:K×K) :
    (chart t p).1=0 ↔ p∈projectiveLine t := by
  cases t with
  | none => exact (mem_vertical p).symm
  | some a =>
    change p.2-a*p.1=0 ↔ _
    rw [sub_eq_zero,mem_slope]

theorem club_map_invariant (e:(K×K)≃ₗ[K](K×K))(n:ℕ)(U:Submodule (ZMod 2) (K×K))
    (hu:IsTwoClub n U) : IsTwoClub n (U.map ((e.restrictScalars (ZMod 2)).toLinearMap)) := by
  let eF:=e.restrictScalars (ZMod 2)
  change IsTwoClub n (U.map eF.toLinearMap)
  obtain ⟨hU,P,hP,hI,hother⟩:=hu
  refine ⟨((eF.submoduleMap U).finrank_eq).symm.trans hU,
    P.map e.toLinearMap,((e.submoduleMap P).finrank_eq).symm.trans hP,?_,?_⟩
  · have heq:(P.map e.toLinearMap).restrictScalars (ZMod 2)=(P.restrictScalars (ZMod 2)).map eF.toLinearMap := rfl
    rw [heq,←Submodule.map_inf _ eF.injective]
    exact ((eF.submoduleMap (U⊓P.restrictScalars (ZMod 2))).finrank_eq).symm.trans hI
  · intro Q hQ hneq
    let R:=Q.map e.symm.toLinearMap
    have hr:finrank K R=1:=((e.symm.submoduleMap Q).finrank_eq).symm.trans hQ
    have hRQ:R.map e.toLinearMap=Q := by
      rw [Submodule.map_equiv_eq_comap_symm,show R=Q.comap e.toLinearMap from Submodule.map_equiv_eq_comap_symm e.symm Q]
      ext p; simp
    have hn:R≠P:=fun h=>hneq (hRQ.symm.trans (congrArg (fun S:Submodule K (K×K)=>S.map e.toLinearMap) h))
    have hh:=hother R hr hn
    have heq:(R.map e.toLinearMap).restrictScalars (ZMod 2)=(R.restrictScalars (ZMod 2)).map eF.toLinearMap := rfl
    rw [←hRQ,heq,←Submodule.map_inf _ eF.injective]
    exact (((eF.submoduleMap (U⊓R.restrictScalars (ZMod 2))).finrank_eq).symm.trans_le hh)

theorem club_vertical_free (n:ℕ)(U:Submodule (ZMod 2) (K×K))
    (hu:IsTwoClub n U)(hc:Fintype.card K=2^n) :
    ∃W:Submodule (ZMod 2) (K×K),IsTwoClub n W ∧ ∀p∈W,p.1=0→p=0 := by
  obtain ⟨t,ht⟩ := missing_line n U hu.1 hc
  let e:=chart t
  let eF:=e.restrictScalars (ZMod 2)
  refine ⟨U.map eF.toLinearMap,club_map_invariant e n U hu,?_⟩
  intro p hp h0
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hp
  have hv0:v=0:=ht v hv ((chart_fst_zero t v).mp h0)
  rw [hv0,map_zero]

end
end BinaryTwoClub
