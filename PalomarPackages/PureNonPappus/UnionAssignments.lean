module
public import RecskiRankFormula
public import VectorModel

@[expose] public section
namespace Recski
open Set Submodule Module
open RecskiRank
noncomputable section
set_option linter.unusedSectionVars false

variable {K E V₁ V₂:Type*} [Field K] [Fintype E] [DecidableEq E]
variable [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁]
variable [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]

theorem pure_partition_li {I:Type*} (v₁:I→V₁) (v₂:I→V₂) (a:I→Bool) :
    LinearIndependent K (fun i=>RecskiRank.pure v₁ v₂ i (a i)) ↔
      LinearIndependent K (fun i:{i:I//a i=false}=>v₁ i.val) ∧
      LinearIndependent K (fun i:{i:I//a i=true}=>v₂ i.val):=by
  classical
  let S:Set I:={i|a i=false}
  let eq : ({i:I//a i=false}⊕{i:I//a i=true})≃I:=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (by intro i;cases h:a i <;> simp [S,h]))).trans
      (Equiv.Set.sumCompl S)
  let f:=fun i:I=>RecskiRank.pure v₁ v₂ i (a i)
  rw [←linearIndependent_equiv eq,linearIndependent_sum]
  have hL: (f∘eq∘Sum.inl)=
      LinearMap.inl K V₁ V₂ ∘ (fun i:{i:I//a i=false}=>v₁ i.val):=by
    funext i
    change RecskiRank.pure v₁ v₂ i.val (a i.val) = _
    simp [RecskiRank.pure,i.property]
  have hR: (f∘eq∘Sum.inr)=
      LinearMap.inr K V₁ V₂ ∘ (fun i:{i:I//a i=true}=>v₂ i.val):=by
    funext i
    change RecskiRank.pure v₁ v₂ i.val (a i.val) = _
    simp [RecskiRank.pure,i.property]
  have hL' : LinearIndependent K (f∘eq∘Sum.inl)↔
      LinearIndependent K (fun i:{i:I//a i=false}=>v₁ i.val):=by
    rw [hL]
    exact (LinearMap.inl K V₁ V₂).linearIndependent_iff_of_injOn
      (by intro x _ y _ hxy;exact congrArg Prod.fst hxy)
  have hR' : LinearIndependent K (f∘eq∘Sum.inr)↔
      LinearIndependent K (fun i:{i:I//a i=true}=>v₂ i.val):=by
    rw [hR]
    exact (LinearMap.inr K V₁ V₂).linearIndependent_iff_of_injOn
      (by intro x _ y _ hxy;exact congrArg Prod.snd hxy)
  have hd: Disjoint (span K (range (f∘eq∘Sum.inl))) (span K (range (f∘eq∘Sum.inr))):=by
    have hl:span K (range (f∘eq∘Sum.inl))≤LinearMap.ker (LinearMap.snd K V₁ V₂):=by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      rw [hL]
      simp
    have hr:span K (range (f∘eq∘Sum.inr))≤LinearMap.ker (LinearMap.fst K V₁ V₂):=by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      rw [hR]
      simp
    apply disjoint_def.mpr
    intro x hx hy
    have h1:=LinearMap.mem_ker.mp (hl hx)
    have h2:=LinearMap.mem_ker.mp (hr hy)
    exact Prod.ext h2 h1
  change (LinearIndependent K (f∘eq∘Sum.inl) ∧ LinearIndependent K (f∘eq∘Sum.inr) ∧ Disjoint (span K (range (f∘eq∘Sum.inl))) (span K (range (f∘eq∘Sum.inr)))) ↔ _
  simp only [hL',hR',hd,and_true]

variable (v₁:E→V₁) (v₂:E→V₂)
theorem assigned_union_iff (X:Set E) :
    unionIndependent (K:=K) v₁ v₂ X ↔
      ∃ A B:Set E,Disjoint A B ∧ A∪B=X ∧
        LinearIndepOn K v₁ A ∧ LinearIndepOn K v₂ B:=by
  classical
  constructor
  · rintro ⟨a,ha⟩
    let A:Set E:={x|∃i:X,i.val=x∧a i=false}
    let B:Set E:={x|∃i:X,i.val=x∧a i=true}
    have hAB:A∪B=X:=by
      ext x
      constructor
      · rintro (⟨i,rfl,_⟩|⟨i,rfl,_⟩) <;> exact i.property
      · intro hx
        cases h:a ⟨x,hx⟩
        · exact Or.inl ⟨⟨x,hx⟩,rfl,h⟩
        · exact Or.inr ⟨⟨x,hx⟩,rfl,h⟩
    have hd:Disjoint A B:=by
      refine Set.disjoint_left.mpr ?_
      rintro x ⟨i,he,hi⟩ ⟨j,hj,hj'⟩
      have hij:i=j:=Subtype.ext (he.trans hj.symm)
      rw [hij,hj'] at hi
      contradiction
    have hsplit:=(pure_partition_li (v₁:=v₁∘Subtype.val) (v₂:=v₂∘Subtype.val) a).mp ha
    refine ⟨A,B,hd,hAB,?_,?_⟩
    · let e:{i:X//a i=false}≃A:=Equiv.ofBijective
          (fun i=>⟨i.val.val,⟨i.val,rfl,i.property⟩⟩)
          ⟨by intro x y he;apply Subtype.ext;apply Subtype.ext;exact congrArg (fun z:A=>z.val) he,
           by rintro ⟨x,⟨i,hi,ha⟩⟩;exact ⟨⟨i,ha⟩,Subtype.ext hi⟩⟩
      unfold LinearIndepOn
      rw [←linearIndependent_equiv e]
      exact hsplit.1
    · let e:{i:X//a i=true}≃B:=Equiv.ofBijective
          (fun i=>⟨i.val.val,⟨i.val,rfl,i.property⟩⟩)
          ⟨by intro x y he;apply Subtype.ext;apply Subtype.ext;exact congrArg (fun z:B=>z.val) he,
           by rintro ⟨x,⟨i,hi,ha⟩⟩;exact ⟨⟨i,ha⟩,Subtype.ext hi⟩⟩
      unfold LinearIndepOn
      rw [←linearIndependent_equiv e]
      exact hsplit.2
  · rintro ⟨A,B,hd,hAB,hA,hB⟩
    let a:X→Bool:=fun x=>decide (x.val∈B)
    refine ⟨a,(pure_partition_li (v₁:=v₁∘Subtype.val) (v₂:=v₂∘Subtype.val) a).mpr ⟨?_,?_⟩⟩
    · let f:{i:X//a i=false}→A:=fun i=>⟨i.val.val,by
          have hi:i.val.val∈A∪B:=hAB.symm ▸ i.val.property
          have hn:i.val.val∉B:=by simpa [a] using i.property
          exact hi.resolve_right hn⟩
      have hf:Function.Injective f:=by
        intro x y he
        apply Subtype.ext;apply Subtype.ext
        exact congrArg (fun z:A=>z.val) he
      exact hA.comp f hf
    · let f:{i:X//a i=true}→B:=fun i=>⟨i.val.val,by simpa [a] using i.property⟩
      have hf:Function.Injective f:=by
        intro x y he
        apply Subtype.ext;apply Subtype.ext
        exact congrArg (fun z:B=>z.val) he
      exact hB.comp f hf

theorem actual_union_iff (M M₁ M₂:Matroid E)
    (h₁:VectorRepresents (K:=K) M₁ v₁)(h₂:VectorRepresents (K:=K) M₂ v₂):
    UnionOf M M₁ M₂ ↔ M.E=univ ∧ ∀X:Set E,M.Indep X↔unionIndependent (K:=K) v₁ v₂ X:=by
  unfold UnionOf
  simp_rw [h₁.2,h₂.2,←assigned_union_iff]

#print axioms pure_partition_li
#print axioms actual_union_iff
end
end Recski
