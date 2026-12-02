module
public import VectorModel
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
@[expose] public section
namespace Recski
open Set Submodule Module
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {K E V:Type*} [Field K] [Fintype E] [DecidableEq E]
variable [AddCommGroup V] [Module K V] [Module.Finite K V]

lemma li_iff_span_card (v:E→V) (A:Set E) :
    LinearIndepOn K v A ↔ A.ncard=finrank K (span K (v '' A)) := by
  classical
  let : Fintype A:=Fintype.ofFinite _
  have hr : Set.range (fun e:A=>v e.val)=v '' A:=by aesop
  rw [LinearIndepOn,linearIndependent_iff_card_eq_finrank_span,hr,Set.finrank]
  simp

lemma li_aug (v:E→V) {A B:Set E} (ha:LinearIndepOn K v A)
    (hb:LinearIndepOn K v B) (hcard:A.ncard<B.ncard) :
    ∃e∈B,e∉A ∧ LinearIndepOn K v (insert e A) := by
  by_contra h
  have hsub:span K (v '' B)≤span K (v '' A):=by
    apply span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    by_contra hc
    have hn:e∉A:=fun hm=>hc (subset_span ⟨e,hm,rfl⟩)
    exact h ⟨e,he,hn,ha.insert hc⟩
  have hh:=Submodule.finrank_mono hsub
  rw [←(li_iff_span_card v A).mp ha,←(li_iff_span_card v B).mp hb] at hh
  omega

def vecMatroid (v:E→V) : Matroid E :=
  (IndepMatroid.ofFinite Set.finite_univ (LinearIndepOn K v)
    (linearIndepOn_empty _ _) (fun {_ _} h hs=>h.mono hs)
    (fun {_ _} hI hJ hlt=>li_aug v hI hJ hlt) (fun {_} _=>subset_univ _)).matroid

theorem vecMatroid_rep (v:E→V) : VectorRepresents (K:=K) (vecMatroid (K:=K) v) v := by
  refine ⟨rfl,?_⟩
  intro A
  exact IndepMatroid.matroid_indep_iff

def spannedVector (v:E→V) (e:E):span K (range v) := ⟨v e,subset_span ⟨e,rfl⟩⟩
def reducedVector (v:E→V):E→Fin (finrank K (span K (range v)))→K :=
  (Module.finBasis K (span K (range v))).equivFun ∘ spannedVector (K:=K) v

lemma reducedVector_indep (v:E→V) (X:Set E) :
    LinearIndepOn K (reducedVector (K:=K) v) X ↔ LinearIndepOn K v X := by
  let U:=span K (range v)
  let F:U≃ₗ[K] (Fin (finrank K U)→K):=(Module.finBasis K U).equivFun
  change LinearIndependent K (fun x:X=>F (spannedVector (K:=K) v x.val)) ↔
    LinearIndependent K (fun x:X=>v x.val)
  constructor
  · intro h
    have hU:LinearIndependent K (fun x:X=>spannedVector (K:=K) v x.val) :=
      LinearIndependent.of_comp F.toLinearMap h
    exact hU.map' U.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  · intro h
    have hU:LinearIndependent K (fun x:X=>spannedVector (K:=K) v x.val) :=
      LinearIndependent.of_comp U.subtype h
    exact hU.map' F.toLinearMap (LinearMap.ker_eq_bot.mpr F.injective)

lemma reducedVector_rep {M:Matroid E} {v:E→V} (h:VectorRepresents (K:=K) M v):
    VectorRepresents (K:=K) M (reducedVector (K:=K) v) := ⟨h.1,fun X=>(h.2 X).trans (reducedVector_indep (K:=K) v X).symm⟩
lemma reducedVector_span (v:E→V):span K (range (reducedVector (K:=K) v))=⊤ := by
  let U:=span K (range v)
  let F:U≃ₗ[K] (Fin (finrank K U)→K):=(Module.finBasis K U).equivFun
  have hs:span K (range (spannedVector (K:=K) v))=⊤ := by
    apply eq_top_iff.mpr
    intro x _
    have hx:x.val∈span K (range v):=x.property
    have H : (Submodule.span K (range (spannedVector (K:=K) v))).map U.subtype=U := by
      rw [Submodule.map_span,← Set.range_comp]
      rfl
    have hx': x.val∈(span K (range (spannedVector (K:=K) v))).map U.subtype := by rwa [H]
    obtain ⟨y,hy,he⟩:=hx'
    exact (Subtype.ext he) ▸ hy
  change span K (range (F ∘ spannedVector (K:=K) v))=⊤
  rw [Set.range_comp]
  change span K (F.toLinearMap '' range (spannedVector (K:=K) v))=⊤
  rw [←Submodule.map_span,hs,Submodule.map_top,LinearMap.range_eq_top.mpr F.surjective]

#print axioms vecMatroid_rep
#print axioms reducedVector_span
end
end Recski
