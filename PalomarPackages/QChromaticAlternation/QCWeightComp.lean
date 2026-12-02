module
public import QCClassWeights
@[expose] public section
open Finset Function
namespace QC
set_option linter.unusedSectionVars false
variable {V W C:Type*} [Fintype V] [DecidableEq V] [DecidableEq W] [DecidableEq C]

theorem parts_comp (f:V→W) (h:PartType f→C) : parts (h ∘ partOf f) = parts h := by
  ext c
  simp only [mem_parts,Function.comp_apply]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨partOf f v,hv⟩
  · rintro ⟨a,ha⟩
    obtain ⟨v,rfl⟩:=partOf_surj f a
    exact ⟨v,ha⟩

def compPartsEquiv (f:V→W) (h:PartType f→C) : PartType (h ∘ partOf f) ≃ PartType h where
  toFun a:=⟨a.val,by rw [←parts_comp f h]; exact a.property⟩
  invFun a:=⟨a.val,by rw [parts_comp f h]; exact a.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem classWeight_comp (w:V→ℕ) (f:V→W) (h:PartType f→C)
    (a:PartType (h ∘ partOf f)) :
    classWeight w (h ∘ partOf f) a =
      classWeight (classWeight w f) h (compPartsEquiv f h a) := by
  classical
  unfold classWeight
  change (∑ v∈fiber (h ∘ partOf f) a.val,w v) =
    ∑ b∈fiber h a.val,∑ v∈fiber f b.val,w v
  have hm : Set.MapsTo (partOf f) (↑(fiber (h ∘ partOf f) a.val)) (↑(fiber h a.val)) := by
    intro v hv
    exact (mem_fiber h a.val _).mpr ((mem_fiber _ a.val v).mp hv)
  rw [←sum_fiberwise_of_maps_to hm w]
  apply sum_congr rfl
  intro b hb
  apply sum_congr
  · ext v
    simp only [mem_filter,mem_fiber,Function.comp_apply]
    constructor
    · rintro ⟨_,hv⟩
      exact congrArg Subtype.val hv
    · intro hv
      have he : partOf f v=b:=Subtype.ext hv
      exact ⟨by rw [he]; exact (mem_fiber h a.val b).mp hb,he⟩
  · intro _ _; rfl

theorem classWeight_quotient_eq (es:List (Edge V)) (B C0 R:Finset (Edge V))
    (hB:B⊆es.toFinset) (hC:C0⊆es.toFinset) (hR:R⊆es.toFinset)
    (hcy:∀e∈C0,finalClass id es B e.1=finalClass id es B e.2)
    (w:V→ℕ) :
    ∃ e : PartType (finalClass id es (B∪C0∪R)) ≃
        PartType (edgeClass (fun a:Edge V => (partOf (finalClass id es B) a.1,
          partOf (finalClass id es B) a.2)) R),
      ∀ a, classWeight w (finalClass id es (B∪C0∪R)) a =
        classWeight (classWeight w (finalClass id es B))
          (edgeClass (fun e:Edge V=>(partOf (finalClass id es B) e.1,
            partOf (finalClass id es B) e.2)) R) (e a) := by
  let f:=finalClass (id:V→V) es B
  let g:=finalClass (id:V→V) es (B∪C0∪R)
  let h:=quotientClass f es R
  let q:=edgeClass (fun e:Edge V=>(partOf f e.1,partOf f e.2)) R
  have hg:SameClasses g (h∘partOf f) := quotient_sameclasses es B C0 R hB hC hR hcy
  have hh:SameClasses h q := edgeClass_quotient f es R hR
  let e1:=partsEquiv g (h∘partOf f) hg
  let e2:=compPartsEquiv f h
  let e3:=partsEquiv h q hh
  refine ⟨e1.trans (e2.trans e3),?_⟩
  intro a
  calc
    _ = classWeight w (h∘partOf f) (e1 a) := classWeight_equiv w g _ hg a
    _ = classWeight (classWeight w f) h (e2 (e1 a)) := classWeight_comp w f h _
    _ = _ := classWeight_equiv (classWeight w f) h q hh _
end QC
