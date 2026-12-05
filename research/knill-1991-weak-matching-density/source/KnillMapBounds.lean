module
public import KnillRankThree
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.SuccPred

/-!
Injective encodings of genuine order-preserving maps. The target bounds
are deliberately conservative uniform estimates; they verify the full
counterexample in every rank-three ground size with sixteen lower
elements in the source poset, without evaluating a large function space.
-/
@[expose] public section
noncomputable section

namespace KnillWeak
open scoped BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000

abbrev Small (n : ℕ) := {A : Finset (Fin n) // A.card ≤ 2}

def optionSet {n : ℕ} : Option (Fin n) → Finset (Fin n)
  | none => ∅
  | some i => {i}

lemma optionSet_card {n : ℕ} (o : Option (Fin n)) :
    (optionSet o).card ≤ 1 := by cases o <;> simp [optionSet]

def smallPair {n : ℕ} (p : Option (Fin n) × Option (Fin n)) : Small n :=
  ⟨optionSet p.1 ∪ optionSet p.2,by
    have h := Finset.card_union_le (optionSet p.1) (optionSet p.2)
    have h1 := optionSet_card p.1
    have h2 := optionSet_card p.2
    omega⟩

lemma smallPair_surjective (n : ℕ) :
    Function.Surjective (smallPair (n:=n)) := by
  intro A
  by_cases he : A.val = ∅
  · refine ⟨(none,none),Subtype.ext ?_⟩
    simp [smallPair,optionSet,he]
  · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hcard := A.property
    have herase : (A.val.erase i).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hi]
      omega
    by_cases hempty : A.val.erase i = ∅
    · refine ⟨(some i,none),Subtype.ext ?_⟩
      change ({i} : Finset (Fin n)) ∪ ∅ = A.val
      simp only [Finset.union_empty]
      have hx := Finset.insert_erase hi
      rw [hempty] at hx
      exact hx
    · obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hj' : ({j} : Finset (Fin n)) ⊆ A.val.erase i :=
        Finset.singleton_subset_iff.mpr hj
      have hej : ({j} : Finset (Fin n)) = A.val.erase i :=
        Finset.eq_of_subset_of_card_le hj' (by simpa using herase)
      refine ⟨(some i,some j),Subtype.ext ?_⟩
      change ({i} : Finset (Fin n)) ∪ {j} = A.val
      rw [hej,Finset.singleton_union]
      exact Finset.insert_erase hi

lemma small_card_bound (n : ℕ) :
    Fintype.card (Small n) ≤ (n+1)^2 := by
  have h := Fintype.card_le_of_surjective (smallPair (n:=n)) (smallPair_surjective n)
  simpa [Fintype.card_prod,Fintype.card_option,pow_two] using h

/-- All n+1 distinct choices above a given atom: the top, its singleton,
and the n−1 incident pairs. -/
def upperVal {n : ℕ} (i : Fin n) : Option (Fin n) → RankThree n
  | none => ⊤
  | some j => pair i j

lemma upperVal_contains {n : ℕ} (i : Fin n) (o : Option (Fin n)) :
    point i ≤ upperVal i o := by
  cases o <;> simp [upperVal]

lemma upperVal_injective {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    Function.Injective (upperVal i) := by
  intro o p h
  cases o with
  | none =>
    cases p with
    | none => rfl
    | some j =>
      have hc := congrArg (fun a : RankThree n => a.val.card) h
      simp only [upperVal,top_val,Finset.card_univ,Fintype.card_fin,pair_val] at hc
      have hle := (pair i j).property
      have hb := Finset.card_insert_le i ({j} : Finset (Fin n))
      simp at hb
      omega
  | some j =>
    cases p with
    | none =>
      have hc := congrArg (fun a : RankThree n => a.val.card) h
      simp only [upperVal,top_val,Finset.card_univ,Fintype.card_fin,pair_val] at hc
      have hb := Finset.card_insert_le i ({j} : Finset (Fin n))
      simp at hb
      omega
    | some l =>
      have he : (insert i {j} : Finset (Fin n)) = insert i {l} :=
        congrArg Subtype.val h
      have hj : j = i ∨ j = l := by
        have hm : j ∈ (insert i {j} : Finset (Fin n)) := by simp
        rw [he] at hm
        simpa using hm
      have hl : l = i ∨ l = j := by
        have hm : l ∈ (insert i {l} : Finset (Fin n)) := by simp
        rw [←he] at hm
        simpa using hm
      have hjl : j=l := by
        rcases hj with hj | hj
        · rcases hl with hl | hl
          · exact hj.trans hl.symm
          · exact hl.symm
        · exact hj
      simp [hjl]

/-- A genuine map of full type is obtained by assigning the greatest
source element to the full lattice element, and choosing any upper
value independently at every lower source element. -/
def highMap {n k : ℕ} (i : Fin n) (q : Fin k → Option (Fin n)) :
    TypedMaps (Star k) (RankThree n) (point i) Finset.univ :=
  ⟨(fun x => match x with
    | .greatest => ⊤
    | .lower j => upperVal i (q j)),by
    constructor
    · intro x y h
      rcases (star_le x y).mp h with he | he
      · subst y
        exact le_rfl
      · subst y
        exact le_top
    · intro x
      simp only [Finset.mem_univ,iff_true]
      cases x with
      | greatest => exact le_top
      | lower j => exact upperVal_contains i (q j)⟩

lemma highMap_injective {n k : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    Function.Injective (highMap (k:=k) i) := by
  intro q q' h
  funext j
  exact upperVal_injective hn i (congrArg (fun f : TypedMaps (Star k) (RankThree n)
    (point i) Finset.univ => f.val (Star.lower j)) h)

lemma top_type_lower {n k : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    (n+1)^k ≤ Fintype.card (TypedMaps (Star k) (RankThree n) (point i) Finset.univ) := by
  have h := Fintype.card_le_of_injective (highMap (k:=k) i) (highMap_injective hn i)
  simpa [Fintype.card_fun,Fintype.card_option] using h

lemma small_powerset_card {n : ℕ} {b : Finset (Fin n)} (hb : b.card≤2) :
    b.powerset.card ≤ 4 := by
  rw [Finset.card_powerset]
  have hcases : b.card=0 ∨ b.card=1 ∨ b.card=2 := by omega
  rcases hcases with h | h | h <;> simp [h]

/-- Encode the at most four subsets of each small top value. The code
is a deterministic injection on its power set, regardless of the proof
or the particular representation of that top value. -/
def subsetCode {n : ℕ} (b A : Finset (Fin n)) : Fin 4 :=
  if hb : b.card≤2 then
    if hA : A⊆b then
      Fin.castLE (small_powerset_card hb) (b.powerset.equivFin ⟨A,Finset.mem_powerset.mpr hA⟩)
    else 0
  else 0

lemma subsetCode_injective {n : ℕ} (b : Finset (Fin n)) (hb : b.card≤2)
    {A C : Finset (Fin n)} (hA : A⊆b) (hC : C⊆b)
    (he : subsetCode b A = subsetCode b C) : A=C := by
  simp only [subsetCode,dite_eq_left hb,dite_eq_left hA,dite_eq_left hC] at he
  have he' := Fin.castLE_injective (small_powerset_card hb) he
  have he'' := b.powerset.equivFin.injective he'
  exact congrArg Subtype.val he''

abbrev LowType (n k : ℕ) (i : Fin n) :=
  TypedMaps (Star k) (RankThree n) (point i) ∅

lemma lowTop_small {n k : ℕ} {i : Fin n} (f : LowType n k i) :
    (f.val Star.greatest).val.card ≤ 2 := by
  rcases (f.val Star.greatest).property with h | h
  · exact h
  · have hi : point i ≤ f.val Star.greatest := by
      rw [point_le_iff,h]
      simp
    have hf := (f.property.2 Star.greatest).mp hi
    exact False.elim (Finset.notMem_empty _ hf)

/-- Every empty-type map has a small greatest value, and the k lower
values are actual subsets of it, by monotonicity. -/
def lowTop {n k : ℕ} {i : Fin n} (f : LowType n k i) : Small n :=
  ⟨(f.val Star.greatest).val,lowTop_small f⟩

lemma low_subset {n k : ℕ} {i : Fin n} (f : LowType n k i) (j : Fin k) :
    (f.val (Star.lower j)).val ⊆ (f.val Star.greatest).val :=
  f.property.1 (lower_le_greatest j)

def lowEncode {n k : ℕ} {i : Fin n} (f : LowType n k i) :
    Small n × (Fin k → Fin 4) :=
  (lowTop f,fun j=>subsetCode (f.val Star.greatest).val (f.val (Star.lower j)).val)

lemma lowEncode_injective {n k : ℕ} (i : Fin n) :
    Function.Injective (lowEncode (n:=n) (k:=k) (i:=i)) := by
  intro f g h
  have ht : (f.val Star.greatest).val = (g.val Star.greatest).val :=
    congrArg (fun q : Small n × (Fin k → Fin 4) => q.1.val) h
  apply Subtype.ext
  funext x
  cases x with
  | greatest => exact Subtype.ext ht
  | lower j =>
    have he : subsetCode (f.val Star.greatest).val (f.val (Star.lower j)).val =
        subsetCode (g.val Star.greatest).val (g.val (Star.lower j)).val :=
      congrArg (fun q : Small n × (Fin k → Fin 4) => q.2 j) h
    rw [←ht] at he
    apply Subtype.ext
    exact subsetCode_injective _ (lowTop_small f) (low_subset f j)
      (by rw [ht]; exact low_subset g j) he

lemma empty_type_upper {n k : ℕ} (i : Fin n) :
    Fintype.card (LowType n k i) ≤ (n+1)^2 * 4^k := by
  have h := Fintype.card_le_of_injective (lowEncode (n:=n) (k:=k) (i:=i))
    (lowEncode_injective i)
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ (small_card_bound n))

#print axioms top_type_lower
#print axioms empty_type_upper
end KnillWeak
end
