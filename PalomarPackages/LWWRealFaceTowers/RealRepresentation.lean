module
public import LiteralChain
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finite.Basic
@[expose] public section

namespace LWWReal
open Set Submodule Module
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {E F W:Type*} [Fintype E] [DecidableEq E] [Field F]
variable [AddCommGroup W] [Module F W] [Module.Finite F W]

def Represents (M:Matroid E)(v:E→W) : Prop :=
  M.E=univ ∧ ∀ A:Set E, M.Indep A ↔ LinearIndepOn F v A

theorem indep_span_card (v:E→W) (A:Set E) (h:LinearIndepOn F v A) :
    Module.finrank F (Submodule.span F (v '' A))=A.ncard := by
  classical
  let := Fintype.ofFinite A
  have hr : Set.range (fun e:A=>v e.val)=v '' A:=by aesop
  rw [LinearIndepOn,linearIndependent_iff_card_eq_finrank_span,hr,Set.finrank] at h
  simpa [Set.ncard] using h.symm

theorem rank_from_rep (M:Matroid E)(v:E→W)(h:Represents (F:=F) M v)(A:Set E) :
  (M.eRk A).toNat=Module.finrank F (Submodule.span F (v '' A)) := by
  classical
  obtain ⟨I,hI⟩ := M.exists_isBasis A (by rw [h.1]; exact subset_univ _)
  have hli := (h.2 I).mp hI.indep
  have hs : span F (v '' I)=span F (v '' A) := by
    apply le_antisymm
    · exact span_mono (Set.image_mono hI.subset)
    · apply span_le.mpr
      rintro _ ⟨e,he,rfl⟩
      by_contra hn
      have hind : M.Indep (insert e I) := (h.2 _).mpr (hli.insert hn)
      have hm := hI.mem_of_insert_indep he hind
      exact hn (subset_span ⟨e,hm,rfl⟩)
  rw [←hs,indep_span_card v I hli,←hI.encard_eq_eRk]
  rfl

abbrev Core (v:E→W) := Submodule.span F (Set.range v)

def coreVec (v:E→W)(e:E) : Core (F:=F) v := ⟨v e,subset_span ⟨e,rfl⟩⟩

theorem core_indep_iff (v:E→W)(A:Set E) :
   LinearIndepOn F (coreVec (F:=F) v) A ↔ LinearIndepOn F v A := by
  change LinearIndependent F (fun e:A=>coreVec v e.val) ↔ LinearIndependent F (fun e:A=>v e.val)
  constructor
  · intro h
    exact h.map' (Core (F:=F) v).subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  · intro h
    exact LinearIndependent.of_comp (Core (F:=F) v).subtype h

theorem core_rep (M:Matroid E)(v:E→W)(h:Represents (F:=F) M v) :
    Represents (F:=F) M (coreVec (F:=F) v) :=
  ⟨h.1, fun A=>(h.2 A).trans (core_indep_iff v A).symm⟩

theorem core_span_top (v:E→W) :
  span F (Set.range (coreVec (F:=F) v))=⊤ := by
  apply eq_top_iff.mpr
  intro x _
  have h : (span F (Set.range (coreVec (F:=F) v))).map (Core (F:=F) v).subtype=Core (F:=F) v := by
    rw [Submodule.map_span,←Set.range_comp]
    rfl
  have hx : x.val∈(span F (Set.range (coreVec (F:=F) v))).map (Core (F:=F) v).subtype := by rw [h]; exact x.property
  obtain ⟨y,hy,he⟩:=hx
  exact (Subtype.ext he) ▸ hy

theorem core_finrank (M:Matroid E)(v:E→W)(h:Represents (F:=F) M v) :
    Module.finrank F (Core (F:=F) v)=(M.eRk univ).toNat := by
  rw [rank_from_rep M v h,Set.image_univ]

theorem core_subset_rank (M:Matroid E)(v:E→W)(h:Represents (F:=F) M v)(S:Set E) :
    Module.finrank F (span F (coreVec (F:=F) v '' S))=(M.eRk S).toNat :=
  (rank_from_rep M (coreVec v) (core_rep M v h) S).symm

#print axioms core_subset_rank
end
end LWWReal
