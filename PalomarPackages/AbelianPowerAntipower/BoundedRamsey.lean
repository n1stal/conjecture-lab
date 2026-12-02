module
public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
@[expose] public section
namespace AbelianDichotomy
open scoped BigOperators
open Finset

theorem sum_pair_fst {I:Type*}(s:Finset I)(f:I→ℕ×ℕ) :
    (∑i∈s,f i).1=∑i∈s,(f i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => simp [hi,ih]

theorem sum_pair_snd {I:Type*}(s:Finset I)(f:I→ℕ×ℕ) :
    (∑i∈s,f i).2=∑i∈s,(f i).2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => simp [hi,ih]

/-- A bounded form of Mathlib's Gallai--Witt theorem. As in
 Combinatorics.exists_mono_homothetic_copy, use Hales--Jewett and the
 sum map from the finite word cube; the new bounds hold on every image
 point, uniformly in the coloring. -/
theorem bounded_mono_copy (S:Finset (ℕ×ℕ))(K:Type*)[Finite K]:
    ∃ B:ℕ,∀ C:(ℕ×ℕ)→K,∃ q>0,∃ p:(ℕ×ℕ),∃ c:K,
      ∀ x∈S,C (q • x+p)=c ∧ (q • x+p).1≤B ∧ (q • x+p).2≤B := by
  classical
  obtain ⟨ι,_inst,hι⟩:=Combinatorics.Line.exists_mono_in_high_dimension S K
  let W:=∑ x∈S,(x.1+x.2)
  refine ⟨Fintype.card ι*W,?_⟩
  intro C
  obtain ⟨l,c,hl⟩:=hι fun v=>C (∑ i:ι,(v i).val)
  set s:Finset ι:={i | l.idxFun i=none} with hs
  let q:=s.card
  let p:ℕ×ℕ:=∑i∈sᶜ,((l.idxFun i).map (fun x=>x.val)).getD 0
  have hq:0<q := by
    apply Finset.card_pos.mpr
    refine ⟨l.proper.choose,?_⟩
    rw [hs,Finset.mem_filter]
    exact ⟨Finset.mem_univ _,l.proper.choose_spec⟩
  refine ⟨q,hq,p,c,?_⟩
  intro x hx
  have hsum:q • x+p=∑ i:ι,(l ⟨x,hx⟩ i).val := by
    unfold q p
    rw [←Finset.sum_add_sum_compl s]
    congr 1
    · rw [←Finset.sum_const]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hs,Finset.mem_filter] at hi
      rw [l.apply_none _ _ hi.right,Subtype.coe_mk]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [hs,Finset.compl_filter,Finset.mem_filter] at hi
      obtain ⟨y,hy⟩:=Option.ne_none_iff_exists.mp hi.right
      simp [←hy,Option.map_some,Option.getD]
  have hOne:∀z∈S,z.1≤W ∧ z.2≤W := by
    intro z hz
    have hsum:z.1+z.2≤W := by
      exact Finset.single_le_sum (fun x _=>Nat.zero_le (x.1+x.2)) hz
    omega
  refine ⟨?_,?_,?_⟩
  · rw [hsum]
    exact hl ⟨x,hx⟩
  · rw [hsum,sum_pair_fst]
    calc
      _≤∑ _i:ι,W := Finset.sum_le_sum (fun i _=>(hOne _ (l ⟨x,hx⟩ i).property).1)
      _=Fintype.card ι*W := by simp
  · rw [hsum,sum_pair_snd]
    calc
      _≤∑ _i:ι,W := Finset.sum_le_sum (fun i _=>(hOne _ (l ⟨x,hx⟩ i).property).2)
      _=Fintype.card ι*W := by simp

end AbelianDichotomy
