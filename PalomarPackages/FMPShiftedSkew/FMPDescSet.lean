module
public import FMPInverseMatrix
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Fin.Basic

@[expose] public section
open Finset FMP
namespace FMPInverse
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

def values {N K:ℕ}(x:Fin N→Fin K):Finset ℕ := univ.image (fun i=>(x i).val)
theorem values_card {N K:ℕ}(x:Fin N→Fin K)(hx:StrictAnti x):(values x).card=N := by
  rw [values,card_image_of_injective _ (show Function.Injective (fun i:Fin N=>(x i).val) from fun a b he=>hx.injective (Fin.ext he)),card_univ,Fintype.card_fin]
theorem rankGT_values {N K:ℕ}(x:Fin N→Fin K)(hx:StrictAnti x)(i:Fin N):
    rankGT (values x) (x i).val=i.val := by
  unfold rankGT values
  have he:(univ.image (fun j:Fin N=>(x j).val)).filter (fun v=>(x i).val<v)=
      (Iio i).image (fun j=>(x j).val) := by
    ext v
    simp only [mem_filter,mem_image,mem_univ,true_and,mem_Iio]
    constructor
    · rintro ⟨⟨j,rfl⟩,hj⟩
      exact ⟨j,hx.lt_iff_gt.mp hj,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j,rfl⟩,hx hj⟩
  rw [he,card_image_of_injective _ (show Function.Injective (fun i:Fin N=>(x i).val) from fun a b he=>hx.injective (Fin.ext he)),Fin.card_Iio]

theorem rankGT_injective (P:Finset ℕ) :
    Set.InjOn (rankGT P) (↑P:Set ℕ) := by
  intro a ha b hb he
  by_contra hne
  have hlt : ∀ a b:ℕ, a∈P → b∈P → a<b → rankGT P b < rankGT P a:=by
    intro a b ha hb h
    unfold rankGT
    apply card_lt_card
    rw [ssubset_iff_subset_ne]
    refine ⟨?_,?_⟩
    · intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,h.trans (mem_filter.mp hx).2⟩
    ·
      intro he
      have hb':b∈P.filter (fun v=>a<v):=mem_filter.mpr ⟨hb,h⟩
      rw [←he] at hb'
      exact (lt_irrefl b) (mem_filter.mp hb').2
  rcases lt_or_gt_of_ne hne with h|h
  · have hh:=hlt a b ha hb h; omega
  · have hh:=hlt b a hb ha h; omega

abbrev DescSet (u m:ℕ→ℕ)(off N K:ℕ) :=
  {P:Finset ℕ // P⊆range K ∧ P.card=N ∧
    ∀v∈P,m (off+rankGT P v)≤v ∧ v≤u (off+rankGT P v+1)}

instance (u m:ℕ→ℕ)(off N K:ℕ):Finite (DescSet u m off N K) := by
  apply Finite.of_injective (f:=fun P:DescSet u m off N K =>
    (⟨P.val,mem_powerset.mpr P.property.1⟩ : ↥((range K).powerset)))
  intro a b he
  exact Subtype.ext (congrArg (fun P : ↥((range K).powerset) => P.val) he)

noncomputable instance (u m:ℕ→ℕ)(off N K:ℕ):Fintype (DescSet u m off N K):=Fintype.ofFinite _

def descSetOfSeq {u m:ℕ→ℕ}{off N K:ℕ}(x:DescSeq u m off N K):
    DescSet u m off N K := by
  refine ⟨values x.val,?_,values_card _ x.property.1,?_⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩:=mem_image.mp hv
    exact mem_range.mpr (x.val i).isLt
  · intro v hv
    obtain ⟨i,_,rfl⟩:=mem_image.mp hv
    rw [rankGT_values _ x.property.1]
    exact x.property.2 i

def descValues {u m:ℕ→ℕ}{off N K:ℕ}(P:DescSet u m off N K)(i:Fin N):Fin K :=
  ⟨P.val.orderEmbOfFin P.property.2.1 (Fin.rev i),
    mem_range.mp (P.property.1 (orderEmbOfFin_mem _ _ _))⟩

theorem descValues_antitone {u m:ℕ→ℕ}{off N K:ℕ}(P:DescSet u m off N K):
    StrictAnti (descValues P) := by
  intro i j hij
  exact (P.val.orderEmbOfFin P.property.2.1).strictMono (Fin.rev_strictAnti hij)

theorem descValues_image {u m:ℕ→ℕ}{off N K:ℕ}(P:DescSet u m off N K):
    values (descValues P)=P.val := by
  ext v
  constructor
  · intro hv
    obtain ⟨i,_,rfl⟩:=mem_image.mp hv
    exact orderEmbOfFin_mem _ _ _
  · intro hv
    let e:=P.val.orderIsoOfFin P.property.2.1
    let i:=Fin.rev (e.symm ⟨v,hv⟩)
    refine mem_image.mpr ⟨i,mem_univ _,?_⟩
    change P.val.orderEmbOfFin P.property.2.1 (Fin.rev i)=v
    rw [show Fin.rev i=e.symm ⟨v,hv⟩ by simp [i]]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨v,hv⟩)

def descSeqOfSet {u m:ℕ→ℕ}{off N K:ℕ}(P:DescSet u m off N K):
    DescSeq u m off N K := by
  refine ⟨descValues P,descValues_antitone P,?_⟩
  intro i
  have hr := rankGT_values (descValues P) (descValues_antitone P) i
  rw [descValues_image] at hr
  have hh:=P.property.2.2 (descValues P i).val (orderEmbOfFin_mem _ _ _)
  rwa [hr] at hh

def descEquiv {u m:ℕ→ℕ}{off N K:ℕ}:
    DescSeq u m off N K ≃ DescSet u m off N K where
  toFun := descSetOfSeq
  invFun := descSeqOfSet
  left_inv x:=by
    apply Subtype.ext
    funext i
    apply Fin.ext
    change (descValues (descSetOfSeq x) i).val=(x.val i).val
    have hr1:=rankGT_values (descValues (descSetOfSeq x)) (descValues_antitone _) i
    rw [descValues_image] at hr1
    have hr2:=rankGT_values x.val x.property.1 i
    apply rankGT_injective (values x.val)
    · exact orderEmbOfFin_mem _ _ _
    · exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    · exact hr1.trans hr2.symm
  right_inv P:=Subtype.ext (descValues_image P)

#print axioms descEquiv
end
end FMPInverse
