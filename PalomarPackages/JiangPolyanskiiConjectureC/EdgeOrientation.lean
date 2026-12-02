module
public import LocalSparsity
public import Mathlib.Combinatorics.Hall.Finite
@[expose] public section
open Finset
open scoped BigOperators
namespace JiangPolyanskii
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
variable {W:Type*} [Fintype W] [DecidableEq W]
variable (H:SimpleGraph W) [DecidableRel H.Adj]
variable (key:W→ℕ)

def edgePairs : Finset (W×W) :=
  (univ ×ˢ univ).filter fun p=> H.Adj p.1 p.2 ∧ key p.1 < key p.2

abbrev EPair := ↥(edgePairs H key)

def endpoints (e:EPair H key) :Finset W := {e.val.1,e.val.2}

omit [DecidableEq W] in
lemma edgePair_adj (e:EPair H key) : H.Adj e.val.1 e.val.2 :=
  (mem_filter.mp e.property).2.1

omit [DecidableEq W] in
lemma edgePair_lt (e:EPair H key) : key e.val.1<key e.val.2 :=
  (mem_filter.mp e.property).2.2

theorem sparse_orientation {N K:ℕ} (σ:LiftSample N)
    (hs:LocallySparse σ K) (hW:Fintype.card W≤K)
    (f:W↪Vertex N) (hf:∀u v,H.Adj u v→(liftGraph σ).Adj (f u) (f v)) :
    ∃ out:EPair H (fun w=>baseCode (f w).1)→W,Function.Injective out ∧
      ∀ e,out e∈endpoints H (fun w=>baseCode (f w).1) e := by
  classical
  let key':W→ℕ:=fun w=>baseCode (f w).1
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' (endpoints H key')).mp
  intro F
  let U:=F.biUnion (endpoints H key')
  let S:=U.image f
  have hSc:S.card=U.card:=Finset.card_image_of_injective _ f.injective
  have hSK:S.card≤K:=hSc.le.trans ((card_le_univ U).trans hW)
  have hh:=hs S hSK
  let fold:EPair H key'→Vertex N×Vertex N:=fun e=>(f e.val.1,f e.val.2)
  have hfold:Function.Injective fold:=by
    intro a b he
    apply Subtype.ext
    exact Prod.ext (f.injective (congrArg Prod.fst he)) (f.injective (congrArg Prod.snd he))
  have hsub:F.image fold ⊆ localEdges σ S := by
    intro p hp
    obtain ⟨e,he,rfl⟩:=mem_image.mp hp
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨?_,?_⟩,hf _ _ (edgePair_adj H key' e),edgePair_lt H key' e⟩
    · apply mem_image_of_mem
      exact mem_biUnion.mpr ⟨e,he,by simp [endpoints]⟩
    · apply mem_image_of_mem
      exact mem_biUnion.mpr ⟨e,he,by simp [endpoints]⟩
  calc
    F.card=(F.image fold).card:=(card_image_of_injective _ hfold).symm
    _≤(localEdges σ S).card:=card_le_card hsub
    _≤S.card:=hh
    _=U.card:=hSc

#print axioms sparse_orientation
end
end JiangPolyanskii
