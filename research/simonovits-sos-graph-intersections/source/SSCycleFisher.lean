module
public import SSGraphBase
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace SSGraphIntersections
namespace UnionCounterexample
open Finset
open scoped Classical

private def fisherVec {β : Type} [DecidableEq β] (S : Finset β) (c : ℝ) : Option β → ℝ
  | none => c
  | some x => if x∈S then 1 else 0

private lemma fisherDot {β : Type} [Fintype β] [DecidableEq β]
    (A B : Finset β) (c : ℝ) :
    (∑ x, fisherVec A c x * fisherVec B 1 x) = c+(↑(A∩B).card:ℝ) := by
  classical
  rw [Fintype.sum_option]
  simp only [fisherVec,mul_one]
  congr 1
  calc
    _ = ∑ x:β, if x∈A∩B then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases ha:x∈A <;> by_cases hb:x∈B <;> simp [ha,hb]
    _ = _ := by
      have hf : (univ.filter (fun x:β=>x∈A∩B))=A∩B := by ext x; simp
      rw [Finset.sum_boole,hf]

/-- Finite constant-intersection bound without a uniform row-size
assumption. The single extra affine coordinate accounts for a possible
row whose own cardinality equals the common pair-intersection size. -/
theorem constant_intersection_card {β : Type} [Fintype β] [DecidableEq β]
    (F : Finset (Finset β)) (k : ℕ)
    (h : ∀ A∈F,∀ B∈F,A≠B→(A∩B).card=k) :
    F.card ≤ Fintype.card β+1 := by
  classical
  let sz : F→ℕ := fun A=>A.val.card
  let c : F→ℝ := fun A=>if sz A=k then 1 else -(k:ℝ)
  let X : F→Option β→ℝ := fun A=>fisherVec A.val (c A)
  let Y : F→Option β→ℝ := fun A=>fisherVec A.val 1
  have diag (A:F) : (∑ x,X A x*Y A x)≠0 := by
    dsimp only [X,Y]
    rw [fisherDot,Finset.inter_self]
    by_cases he:sz A=k
    · simp only [c,if_pos he]
      have hh := Nat.cast_nonneg (α:=ℝ) A.val.card
      linarith
    · simp only [c,if_neg he]
      have hh : (↑A.val.card:ℝ)≠↑k := by exact_mod_cast he
      exact fun hz=>hh (by linarith)
  have cross (A B:F) (hne:A≠B) (hs:sz B≤sz A) :
      (∑ x,X A x*Y B x)=0 := by
    have hn : A.val≠B.val := fun he=>hne (Subtype.ext he)
    have hk := h _ A.property _ B.property hn
    have hstrict : sz A≠k := by
      intro he
      have hw : A.val∩B.val=A.val :=
        Finset.eq_of_subset_of_card_le inter_subset_left (by exact (hk.trans he.symm).ge)
      have hsub : A.val⊆B.val := by
        intro x hx
        have hx' : x∈A.val∩B.val := hw.symm ▸ hx
        exact (mem_inter.mp hx').2
      exact hn (Finset.eq_of_subset_of_card_le hsub hs)
    dsimp only [X,Y]
    rw [fisherDot,hk]
    simp [c,hstrict]
  have hli : LinearIndependent ℝ X := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    by_contra hbad
    let T := (univ : Finset F).filter fun j=>g j≠0
    have hT : T.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hbad⟩⟩
    obtain ⟨j,hj,hmin⟩:=T.exists_min_image sz hT
    have hj0 : g j≠0 := (mem_filter.mp hj).2
    have z (x:Option β) : (∑ a,g a*X a x)=0 := by
      have hx:=congrFun hg x
      simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hx
    have z' : (∑ a,g a*(∑ x,X a x*Y j x))=0 := by
      calc
        _ = ∑ x,∑ a,(g a*X a x)*Y j x := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x hx
          apply Finset.sum_congr rfl; intro a ha
          ring
        _ = 0 := by simp_rw [←Finset.sum_mul,z,zero_mul];simp
    rw [Finset.sum_eq_single j] at z'
    · exact (mul_ne_zero hj0 (diag j)) z'
    · intro a ha haj
      by_cases ha0:g a=0
      · simp [ha0]
      · have hat : a∈T := mem_filter.mpr ⟨mem_univ _,ha0⟩
        rw [cross a j haj (hmin _ hat),mul_zero]
    · simp
  have hh := hli.fintype_card_le_finrank
  simpa [Fintype.card_coe,Module.finrank_fintype_fun_eq_card,Fintype.card_option] using hh

end UnionCounterexample
end SSGraphIntersections
#print axioms SSGraphIntersections.UnionCounterexample.constant_intersection_card
