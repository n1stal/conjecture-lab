module
public import Progression
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
@[expose] public section
namespace AbelianDichotomy
open scoped BigOperators
variable {α:Type*} [hDec:DecidableEq α]

def blockParikh (w:ℕ→α) (t n:ℕ) : α→ℕ :=
  fun a => ((Finset.range n).filter (fun j=>w (t+j)=a)).card

def prefixParikh (w:ℕ→α) (t:ℕ) : α→ℤ :=
  fun a => ∑ j∈Finset.range t, if w j=a then (1:ℤ) else 0

def AbelianPower (w:ℕ→α) (m:ℕ) : Prop :=
  ∃ t n:ℕ,0<n ∧ ∀i j:Fin m,
    blockParikh w (t+i.val*n) n = blockParikh w (t+j.val*n) n

def AbelianAntiPower (w:ℕ→α) (k:ℕ) : Prop :=
  ∃ t n:ℕ,0<n ∧ Function.Injective (fun i:Fin k=>blockParikh w (t+i.val*n) n)

theorem prefix_delta_parikh (w:ℕ→α) (t n:ℕ) (a:α) :
    prefixParikh w (t+n) a-prefixParikh w t a=(blockParikh w t n a:ℤ) := by
  unfold prefixParikh blockParikh
  rw [Finset.sum_range_add, add_sub_cancel_left]
  rw [←Finset.sum_filter]
  simp

theorem blockDelta_parikh (w:ℕ→α) (t n i:ℕ) (a:α) :
    blockDelta (prefixParikh w) t n i a =
      (blockParikh w (t+i*n) n a:ℤ) := by
  change prefixParikh w (t+(i+1)*n) a-prefixParikh w (t+i*n) a=_
  rw [show t+(i+1)*n=t+i*n+n by ring]
  exact prefix_delta_parikh w _ _ a

theorem blockDelta_eq_iff (w:ℕ→α) (t n i j:ℕ) :
    blockDelta (prefixParikh w) t n i=blockDelta (prefixParikh w) t n j ↔
    blockParikh w (t+i*n) n=blockParikh w (t+j*n) n := by
  constructor
  · intro h
    funext a
    have ha:=congrFun h a
    rw [blockDelta_parikh,blockDelta_parikh] at ha
    exact_mod_cast ha
  · intro h
    funext a
    rw [blockDelta_parikh,blockDelta_parikh,h]

theorem addPower_iff_word (w:ℕ→α) (m:ℕ) :
    AddPower (prefixParikh w) m ↔ AbelianPower w m := by
  constructor <;> rintro ⟨t,n,hn,h⟩ <;> refine ⟨t,n,hn,?_⟩
  · intro i j
    exact (blockDelta_eq_iff w t n _ _).mp (h i j)
  · intro i j
    exact (blockDelta_eq_iff w t n _ _).mpr (h i j)

theorem addAnti_iff_word (w:ℕ→α) (k:ℕ) :
    AddAnti (prefixParikh w) k ↔ AbelianAntiPower w k := by
  constructor <;> rintro ⟨t,n,hn,h⟩ <;> refine ⟨t,n,hn,?_⟩
  · intro i j hEq
    exact h ((blockDelta_eq_iff w t n _ _).mpr hEq)
  · intro i j hEq
    exact h ((blockDelta_eq_iff w t n _ _).mp hEq)

theorem word_dichotomy_from_additive
    (h:∀ f:ℕ→(α→ℤ),(∀m,AddPower f m)∨(∀k,AddAnti f k)) (w:ℕ→α) :
    (∀m,AbelianPower w m)∨(∀k,AbelianAntiPower w k) := by
  rcases h (prefixParikh w) with h|h
  · exact Or.inl (fun m=>(addPower_iff_word w m).mp (h m))
  · exact Or.inr (fun k=>(addAnti_iff_word w k).mp (h k))

end AbelianDichotomy
