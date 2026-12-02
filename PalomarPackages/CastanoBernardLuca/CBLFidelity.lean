module
public import CBLSource
public import Mathlib.Data.List.Nodup
@[expose] public section
open Finset
namespace CBL

/-- Enumerate all possible multiplicities of the non-unit weights, with total
at most n. The remaining n−weightSum is the unique number of copies of 1. -/
def assignments : List ℕ → ℕ → List (List ℕ)
  | [],_ => [[]]
  | a::W,n => (List.range (n/a+1)).flatMap fun j =>
      (assignments W (n-a*j)).map (fun tail=>j::tail)

def weightSum (W xs:List ℕ) : ℕ := ((W.zip xs).map fun z=>z.1*z.2).sum

theorem assignments_mem (W:List ℕ) (hW:positiveWeights W) (n:ℕ) (xs:List ℕ) :
    xs∈assignments W n ↔ xs.length=W.length ∧ weightSum W xs≤n := by
  induction W generalizing n xs with
  | nil => simp [assignments,weightSum]
  | cons a W ih =>
    have ha:0<a:=hW a (by simp)
    have ht:=positive_tail hW
    cases xs with
    | nil =>
      simp only [assignments,List.mem_flatMap,List.mem_range,List.mem_map,List.length_nil,
        List.length_cons,Nat.zero_ne_add_one,false_and,iff_false]
      rintro ⟨j,_,tail,_,h⟩
      contradiction
    | cons j xs =>
      simp only [assignments,List.mem_flatMap,List.mem_range,List.mem_map,List.cons.injEq,List.length_cons]
      constructor
      · rintro ⟨i,hi,tail,htail,he,hf⟩
        subst i
        subst tail
        have hdiv:j≤n/a:=by omega
        have hj:a*j≤n:=by
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le ha).mp hdiv
        have h:= (ih ht (n-a*j) xs).mp htail
        simp [h.1,weightSum] at *
        omega
      · rintro ⟨hl,hw⟩
        have hw':a*j+weightSum W xs≤n:=hw
        have hj:a*j≤n:=by omega
        have hdiv:j≤n/a:=by
          apply (Nat.le_div_iff_mul_le ha).mpr
          simpa [Nat.mul_comm] using hj
        refine ⟨j,by omega,xs,?_,rfl,rfl⟩
        apply (ih ht _ _).mpr
        exact ⟨by omega,by omega⟩

theorem assignments_nodup (W:List ℕ) (n:ℕ) : (assignments W n).Nodup := by
  induction W generalizing n with
  | nil => simp [assignments]
  | cons a W ih =>
    rw [assignments,List.nodup_flatMap]
    refine ⟨?_,?_⟩
    · intro j _
      apply (ih _).map
      intro u v he
      simpa using he
    · apply (List.nodup_range).imp
      intro j k hjk t hj hk
      obtain ⟨u,_,he⟩:=List.mem_map.mp hj
      obtain ⟨v,_,hf⟩:=List.mem_map.mp hk
      rw [←he,List.cons.injEq] at hf
      exact hjk hf.1.symm

lemma list_range_sum (f:ℕ→ℕ) (m:ℕ) :
    ((List.range m).map f).sum=∑ j∈range m,f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]
    simp

theorem part_eq_assignments (W:List ℕ) (hW:positiveWeights W) (n:ℕ) :
    part W n=((assignments W n).length:ℤ) := by
  induction W generalizing n with
  | nil => simp [part,assignments]
  | cons a W ih =>
    have ha:0<a:=hW a (by simp)
    have ht:=positive_tail hW
    rw [part_cons _ _ _ (by omega)]
    simp only [Int.toNat_natCast,assignments,List.length_flatMap,List.length_map,list_range_sum]
    push_cast
    apply sum_congr rfl
    intro j hj
    have hdiv:j≤n/a:=by simpa [mem_range] using hj
    have hm:a*j≤n:=by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le ha).mp hdiv
    rw [←Nat.cast_mul,←Nat.cast_sub hm]
    exact ih ht _

/-- Exact counting fidelity: restrictedCount enumerates each admissible
non-unit multiplicity vector once, and no others. Unit multiplicity is the
unique remaining amount. This is a cardinality proof, not a numeric test. -/
theorem restrictedCount_multiplicities (A:Set ℕ) (n:ℕ) :
    ∃ L:List (List ℕ), L.Nodup ∧ (L.length:ℤ)=restrictedCount A n ∧
      ∀ xs:List ℕ, xs∈L ↔ xs.length=(boundedWeights A n).length ∧ weightSum (boundedWeights A n) xs≤n := by
  have hp:positiveWeights (boundedWeights A n) := fun a ha=>by have := (mem_boundedWeights A n a).mp ha; omega
  exact ⟨assignments _ _,assignments_nodup _ _,(part_eq_assignments _ hp _).symm,assignments_mem _ hp _⟩

#print axioms restrictedCount_multiplicities
end CBL
