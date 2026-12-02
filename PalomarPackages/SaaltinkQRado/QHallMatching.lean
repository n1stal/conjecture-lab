module
public import QHallGreedy
public import Mathlib.Combinatorics.Hall.Finite
@[expose] public section
namespace QMatroidConnectivity
open FulcherCoord Module Submodule Classical
noncomputable section
variable {F V I:Type*} [hF:Field F] [hV:AddCommGroup V] [hM:Module F V] [hD:FiniteDimensional F V] [hI:Fintype I] [hDec:DecidableEq I]

def QTransversal (X:I→Submodule F V) (T:Submodule F V) : Prop :=
  dim T=Fintype.card I ∧
    ∀ b:Basis (Fin (Fintype.card I)) F T, ∃ f:I→Fin (Fintype.card I),
      Function.Injective f ∧ ∀ i,(b (f i)).val∉X i

omit hD hI hDec in
theorem mem_avoidIntersection (X:I→Submodule F V) (J:Finset I) (v:V) :
    v∈avoidIntersection X J ↔ ∀j∈J,v∈X j := by
  classical
  constructor
  · intro hv j hj
    exact (show avoidIntersection X J≤X j from Finset.inf_le hj) hv
  · intro hv
    have hh:F∙v≤avoidIntersection X J:=by
      apply Finset.le_inf
      intro j hj
      exact Submodule.span_le.mpr (by simpa using hv j hj)
    exact hh (mem_span_singleton_self v)

omit hDec in
theorem basis_inside_count_le (T S:Submodule F V) {k:ℕ} (b:Basis (Fin k) F T) :
    (Finset.univ.filter (fun j=>(b j).val∈S)).card≤dim (T⊓S) := by
  classical
  let J:=Finset.univ.filter (fun j=>(b j).val∈S)
  let v:↥J→↥(T⊓S):=fun j=>⟨(b j.val).val,(b j.val).property,(Finset.mem_filter.mp j.property).2⟩
  have hli:=b.linearIndependent.comp (fun j:↥J=>j.val) Subtype.val_injective
  have hliV:=hli.map' T.subtype T.ker_subtype
  have hli' : LinearIndependent F v:=by
    apply LinearIndependent.of_comp (T⊓S).subtype
    exact hliV
  have hcard:=hli'.fintype_card_le_finrank
  rw [Fintype.card_coe] at hcard; exact hcard

omit hDec in
theorem adapted_basis_inside (T S:Submodule F V) {k:ℕ} (hk:dim T=k) :
    ∃ b:Basis (Fin k) F T,dim (T⊓S)≤(Finset.univ.filter (fun j=>(b j).val∈S)).card := by
  classical
  let b0:=Module.finBasis F ↥(T⊓S)
  let i: ↥(T⊓S)→ₗ[F]↥T:=inclusion inf_le_left
  let v:=i ∘ b0
  have hli:LinearIndependent F v:=b0.linearIndependent.map' i (LinearMap.ker_eq_bot.mpr (inclusion_injective _))
  let b:=Basis.extend hli.linearIndepOn_id
  let e:=b.indexEquiv (Module.finBasis F T)
  let e' : _ ≃ Fin k:=e.trans (finCongr hk)
  let c:=b.reindex e'
  have hv:∀ j:Fin (dim (T⊓S)),v j∈Set.range c:=by
    intro j
    have h: v j ∈ hli.linearIndepOn_id.extend (Set.subset_univ _):=hli.linearIndepOn_id.subset_extend _ ⟨j,rfl⟩
    refine ⟨e' ⟨v j,h⟩,?_⟩
    simp [c,b]
  choose f hf using hv
  have hmem:∀j,(c (f j)).val∈S:=by
    intro j
    rw [hf]
    exact (b0 j).property.2
  let J:=Finset.univ.filter (fun j=>(c j).val∈S)
  let g:Fin (dim (T⊓S))→↥J:=fun j=>⟨f j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmem j⟩⟩
  have hginj:Function.Injective g:=by
    intro a b hab
    apply hli.injective
    have hf':f a=f b:=congrArg Subtype.val hab
    rw [←hf a,←hf b,hf']
  refine ⟨c,?_⟩
  have hc:=Fintype.card_le_of_injective g hginj
  rw [Fintype.card_coe,Fintype.card_fin] at hc; exact hc

omit hD hDec in
theorem neighbors_eq (X:I→Submodule F V) (T:Submodule F V) {k:ℕ} (b:Basis (Fin k) F T) (J:Finset I) :
    J.biUnion (fun i=>Finset.univ.filter (fun j=>(b j).val∉X i)) =
      Finset.univ.filter (fun j=>(b j).val∉avoidIntersection X J) := by
  classical
  ext j
  simp only [Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and,mem_avoidIntersection]
  push Not
  rfl

omit hDec in
theorem qtransversal_iff_hall (X:I→Submodule F V) (T:Submodule F V) :
    QTransversal X T ↔ dim T=Fintype.card I ∧ QHall X T := by
  classical
  constructor
  · rintro ⟨hd,hm⟩
    refine ⟨hd,?_⟩
    intro J
    obtain ⟨b,hb⟩:=adapted_basis_inside T (avoidIntersection X J) hd
    obtain ⟨f,hf,havoid⟩:=hm b
    have hhall: J.card≤(J.biUnion (fun i=>Finset.univ.filter (fun j=>(b j).val∉X i))).card:=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' _).mpr ⟨f,hf,fun i=>by simp [havoid i]⟩ J
    rw [neighbors_eq] at hhall
    have hcard:=Finset.card_filter_add_card_filter_not (s:=(Finset.univ:Finset (Fin (Fintype.card I)))) (fun j=>(b j).val∈avoidIntersection X J)
    simp only [Finset.card_univ,Fintype.card_fin] at hcard
    omega
  · rintro ⟨hd,hT⟩
    refine ⟨hd,?_⟩
    intro b
    have hh : ∀ J:Finset I,J.card≤(J.biUnion (fun i=>Finset.univ.filter (fun j=>(b j).val∉X i))).card := by
      intro J
      rw [neighbors_eq]
      have hle:=basis_inside_count_le T (avoidIntersection X J) b
      have hcard:=Finset.card_filter_add_card_filter_not (s:=(Finset.univ:Finset (Fin (Fintype.card I)))) (fun j=>(b j).val∈avoidIntersection X J)
      simp only [Finset.card_univ,Fintype.card_fin] at hcard
      have h:=hT J
      omega
    obtain ⟨f,hf,ha⟩:=(Finset.all_card_le_biUnion_card_iff_existsInjective' _).mp hh
    exact ⟨f,hf,fun i=>(Finset.mem_filter.mp (ha i)).2⟩
#print axioms qtransversal_iff_hall
end
end QMatroidConnectivity
