module
public import QCQuotient
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Sum
@[expose] public section
open Finset Function
namespace QC
set_option linter.unusedSectionVars false
variable {V W C E : Type*} [Fintype V] [DecidableEq V] [DecidableEq W] [DecidableEq C] [DecidableEq E]

def classWeight (w : V→ℕ) (f : V→W) (a : PartType f) : ℕ :=
  ∑ v∈fiber f a.val, w v

theorem classWeight_pos (w : V→ℕ) (hw : ∀v,0<w v) (f : V→W) (a : PartType f) :
    0<classWeight w f a := by
  obtain ⟨v,hv⟩:=(mem_parts f a.val).mp a.property
  exact lt_of_lt_of_le (hw v) (single_le_sum (fun _ _ => Nat.zero_le _) ((mem_fiber f _ _).mpr hv))

theorem classWeight_one (f : V→W) (a:PartType f) :
    classWeight (fun _=>1) f a = partWeight f a := by simp [classWeight,partWeight]

theorem classWeight_equiv (w : V→ℕ) (f : V→W) (g : V→C) (h : SameClasses f g)
    (a:PartType f) : classWeight w f a = classWeight w g (partsEquiv f g h a) := by
  unfold classWeight
  congr 1
  ext v
  simp only [mem_fiber]
  change f v = a.val ↔ g v = g (partRep f a)
  rw [← partRep_val f a,h]

theorem sum_classWeight (w : V→ℕ) (f : V→W) :
    ∑ a:PartType f,classWeight w f a = ∑ v:V,w v := by
  classical
  change ∑ a∈(parts f).attach, ∑ v∈fiber f a.val, w v = ∑ v:V,w v
  rw [Finset.sum_attach (parts f) (fun a => ∑ v∈fiber f a,w v)]
  exact sum_fiberwise_of_maps_to (s:=univ) (t:=parts f) (g:=f)
    (fun v _ => (mem_parts f (f v)).mpr ⟨v,rfl⟩) w

theorem sum_mul_classWeight (w : V→ℕ) (f : V→W) (c : PartType f→ℕ) :
    ∑ v:V,w v * c (partOf f v) = ∑ a:PartType f,classWeight w f a * c a := by
  classical
  have h:=sum_fiberwise_of_maps_to
    (s:=(univ : Finset V)) (t:=(univ : Finset (PartType f))) (g:=partOf f)
    (fun _ _ => mem_univ _) (fun v => w v * c (partOf f v))
  rw [←h]
  apply sum_congr rfl
  intro a ha
  unfold classWeight
  rw [sum_mul]
  have heq : (univ.filter (fun v : V => partOf f v = a)) = fiber f a.val := by
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_fiber]
    exact Subtype.ext_iff
  rw [heq]
  apply sum_congr rfl
  intro v hv
  have he : partOf f v = a := Subtype.ext ((mem_fiber f a.val v).mp hv)
  rw [he]

noncomputable def edgeClass (uv : E→Edge V) (A : Finset E) : V→V :=
  foldMerge id (A.toList.map uv)

def EdgeCompatible {D : Type*} (uv : E→Edge V) (A : Finset E) (f : V→D) : Prop :=
  ∀ e∈A, f (uv e).1=f (uv e).2

theorem edgeClass_spec {D : Type*} (uv : E→Edge V) (A:Finset E) (f:V→D) :
    Coarser (edgeClass uv A) f ↔ EdgeCompatible uv A f := by
  rw [edgeClass,foldMerge_id_spec]
  constructor
  · intro h e he
    exact h _ (List.mem_map.mpr ⟨e,by simpa using he,rfl⟩)
  · intro h e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact h a (by simpa using ha)

theorem edgeClass_quotient (f:V→W) (es:List (Edge V)) (R:Finset (Edge V))
    (hR:R⊆es.toFinset) :
    SameClasses (quotientClass f es R) (edgeClass (fun e:Edge V => (partOf f e.1,partOf f e.2)) R) := by
  intro x y
  let h:=quotientClass f es R
  let g:=edgeClass (fun e:Edge V => (partOf f e.1,partOf f e.2)) R
  have h1 : Coarser h g := by
    apply (quotient_spec f es R g).mpr
    intro e _ he
    exact ((edgeClass_spec _ _ g).mp (coarser_refl g)) e he
  have h2 : Coarser g h := by
    apply (edgeClass_spec _ _ h).mpr
    intro e he
    exact ((quotient_spec f es R h).mp (coarser_refl h)) e (List.mem_toFinset.mp (hR he)) he
  exact ⟨h1 x y,h2 x y⟩

noncomputable def compatibleEquiv {D : Type*} (f:V→W) :
    {c:V→D // Coarser f c} ≃ (PartType f→D) where
  toFun c := fun a => c.val (partRep f a)
  invFun c := ⟨c ∘ partOf f, fun x y h => congrArg c ((partOf_eq f x y).mpr h)⟩
  left_inv c := by
    apply Subtype.ext
    funext v
    exact c.property _ _ (part_eq_rep f v)
  right_inv c := by
    funext a
    change c (partOf f (partRep f a)) = c a
    rw [partOf_rep]

end QC
