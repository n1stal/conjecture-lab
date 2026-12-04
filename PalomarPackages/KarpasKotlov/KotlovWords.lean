module

public import KotlovClifford
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.BigOperators

@[expose] public section

/-! Fixed-order words indexed by the actual powerset of k generator slots.
All products used in the argument include their suffixes. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Finset
open scoped BigOperators
namespace KotlovOrientation
variable {n k : ℕ}

section Ring
variable (R : Type*) [CommRing R]

def weightedLin (v : Fin n → R) : Vec R n →ₗ[R] Vec R n where
  toFun := weighted R v
  map_add' := weighted_add R v
  map_smul' := weighted_smul R v

@[simp] theorem weightedLin_apply (v : Fin n → R) (w : Vec R n) :
    weightedLin R v w = weighted R v w := rfl

def wordList (v : Fin k → Fin n → R) : List (Fin k) → (Vec R n →ₗ[R] Vec R n)
  | [] => LinearMap.id
  | i :: l => (weightedLin R (v i)).comp (wordList v l)

@[simp] theorem wordList_nil (v : Fin k → Fin n → R) (w : Vec R n) :
    wordList R v [] w = w := rfl

@[simp] theorem wordList_cons (v : Fin k → Fin n → R) (i : Fin k)
    (l : List (Fin k)) (w : Vec R n) :
    wordList R v (i::l) w = weighted R (v i) (wordList R v l w) := rfl

def word (v : Fin k → Fin n → R) (I : Finset (Fin k)) : Vec R n →ₗ[R] Vec R n :=
  wordList R v (I.sort (·≤·))

@[simp] theorem word_empty (v : Fin k → Fin n → R) (w : Vec R n) :
    word R v ∅ w = w := by simp [word]

theorem word_of_sorted (v : Fin k → Fin n → R) (l : List (Fin k))
    (hn : l.Nodup) (hs : l.Pairwise (·≤·)) :
    word R v l.toFinset = wordList R v l := by
  unfold word
  rw [(List.toFinset_sort (r := (·≤·)) hn).2 hs]

def delta (y : Vertex n) : Vec R n := fun x => if x = y then 1 else 0

end Ring

section Map
variable {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)

theorem map_delta (y : Vertex n) :
    (fun x => f (delta R y x)) = delta T y := by
  funext x
  by_cases h : x = y <;> simp [delta,h]

theorem map_wordList (v : Fin k → Fin n → R) (l : List (Fin k)) (w : Vec R n) :
    (fun x => f (wordList R v l w x)) =
      wordList T (fun j i => f (v j i)) l (fun x => f (w x)) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [wordList_cons]
    rw [map_weighted,ih]

theorem map_word (v : Fin k → Fin n → R) (I : Finset (Fin k)) (w : Vec R n) :
    (fun x => f (word R v I w x)) =
      word T (fun j i => f (v j i)) I (fun x => f (w x)) :=
  map_wordList f v _ w

end Map

theorem sign_rat_ne_zero (x : Vertex n) (i : Fin n) : sign ℚ x i ≠ 0 := by
  intro h
  have hs := sign_sq ℚ x i
  rw [h] at hs
  norm_num at hs

/-- Specialization to k distinct signed coordinate permutations. -/
theorem wordList_special (a : Fin k ↪ Fin n) (c : ℚ) (hc : c ≠ 0)
    (l : List (Fin k)) (hn : l.Nodup) (w : Vec ℚ n) (x : Vertex n) :
    ∃ s : ℚ, s ≠ 0 ∧
      wordList ℚ (fun j i => if i = a j then c else 0) l w x =
        s * w (flipSet (l.toFinset.map a) x) := by
  classical
  induction l generalizing x with
  | nil =>
    exact ⟨1,one_ne_zero,by simp⟩
  | cons j l ih =>
    have hj : j ∉ l := (List.nodup_cons.mp hn).1
    have ht : l.Nodup := (List.nodup_cons.mp hn).2
    have hmem : a j ∉ l.toFinset.map a := by
      intro h
      obtain ⟨j',hj',he⟩ := mem_map.mp h
      have hEq : j' = j := a.injective he
      exact hj (hEq ▸ (List.mem_toFinset.mp hj'))
    obtain ⟨s,hs,hv⟩ := ih ht (flip x (a j))
    refine ⟨c * sign ℚ x (a j) * s,
      mul_ne_zero (mul_ne_zero hc (sign_rat_ne_zero _ _)) hs,?_⟩
    rw [wordList_cons,weighted_single]
    change c * (sign ℚ x (a j) *
        wordList ℚ (fun j i => if i = a j then c else 0) l w (flip x (a j))) = _
    rw [hv,List.toFinset_cons,Finset.map_insert,flipSet_insert hmem]
    ring

theorem word_special (a : Fin k ↪ Fin n) (c : ℚ) (hc : c ≠ 0)
    (I : Finset (Fin k)) (w : Vec ℚ n) (x : Vertex n) :
    ∃ s : ℚ, s ≠ 0 ∧
      word ℚ (fun j i => if i = a j then c else 0) I w x =
        s * w (flipSet (I.map a) x) := by
  have h := wordList_special a c hc (I.sort (·≤·))
    (Finset.sort_nodup _ _) w x
  simpa [word,Finset.sort_toFinset] using h

def Supported (C : Finset (Vertex n)) (w : Vec ℚ n) : Prop :=
  ∀ x, x ∉ C → w x = 0

def cut (C : Finset (Vertex n)) (w : Vec ℚ n) : Vec ℚ n :=
  fun x => if x ∈ C then w x else 0

theorem cut_supported (C : Finset (Vertex n)) (w : Vec ℚ n) :
    Supported C (cut C w) := by
  intro x hx
  simp [cut,hx]

theorem cut_eq_of_supported {C : Finset (Vertex n)} {w : Vec ℚ n}
    (h : Supported C w) : cut C w = w := by
  funext x
  by_cases hx : x ∈ C
  · simp [cut,hx]
  · simp [cut,hx,h x hx]

theorem supported_mono {C D : Finset (Vertex n)} {w : Vec ℚ n}
    (hC : C ⊆ D) (hw : Supported C w) : Supported D w := by
  intro x hx
  exact hw x (fun h => hx (hC h))

def extend (C : Finset (Vertex n)) (w : C → ℚ) : Vec ℚ n :=
  fun x => if h:x∈C then w ⟨x,h⟩ else 0

theorem extend_support (C : Finset (Vertex n)) (w : C → ℚ) :
    Supported C (extend C w) := by
  intro x hx
  simp [extend,hx]

@[simp] theorem extend_apply_mem {C : Finset (Vertex n)} (w : C → ℚ) (x : C) :
    extend C w x = w x := by simp [extend,x.property]

theorem extend_restrict {C : Finset (Vertex n)} {w : Vec ℚ n}
    (h : Supported C w) : extend C (fun x : C => w x) = w := by
  funext x
  by_cases hx : x∈C
  · simp [extend,hx]
  · simp [extend,hx,h x hx]

theorem extend_basis (C : Finset (Vertex n)) (w : C → ℚ) :
    extend C w = ∑ y : C, w y • delta ℚ y.val := by
  classical
  funext x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hx : x ∈ C
  · let y : C := ⟨x,hx⟩
    rw [Finset.sum_eq_single y]
    · simp [extend,delta,y,hx]
    · intro z _ hz
      have hne : x ≠ z.val := fun h => hz (Subtype.ext h.symm)
      simp [delta,hne]
    · simp
  · simp only [extend,hx,dite_eq_right]
    symm
    apply Finset.sum_eq_zero
    intro y _
    have hne : x ≠ y.val := by
      intro he
      exact hx (he.symm ▸ y.property)
    simp [delta,hne]

def extendLin (C : Finset (Vertex n)) : (C → ℚ) →ₗ[ℚ] Vec ℚ n where
  toFun := extend C
  map_add' := by
    intro u v
    funext x
    by_cases h : x ∈ C <;> simp [extend,h]
  map_smul' := by
    intro c w
    funext x
    by_cases h : x ∈ C <;> simp [extend,h]

@[simp] theorem extendLin_apply (C : Finset (Vertex n)) (w : C→ℚ) :
    extendLin C w = extend C w := rfl

end KotlovOrientation
