module
public import WordBridge
@[expose] public section
namespace AbelianDichotomy
open scoped BigOperators
variable {α:Type*} [hDec:DecidableEq α] {L:ℕ}

def finiteBlockParikh (w:Fin L→α) (t n:ℕ) : α→ℕ :=
  fun a => ((Finset.range n).filter fun j=>if h:t+j<L then w ⟨t+j,h⟩=a else False).card

def FiniteAbelianPower (w:Fin L→α) (m:ℕ) : Prop :=
  ∃ t n:ℕ,0<n ∧ t+m*n≤L ∧ ∀i j:Fin m,
    finiteBlockParikh w (t+i.val*n) n=finiteBlockParikh w (t+j.val*n) n

def FiniteAbelianAntiPower (w:Fin L→α) (k:ℕ) : Prop :=
  ∃ t n:ℕ,0<n ∧ t+k*n≤L ∧
    Function.Injective (fun i:Fin k=>finiteBlockParikh w (t+i.val*n) n)

def extendWord (w:Fin L→α) (hL:0<L) (i:ℕ) : α :=
  if h:i<L then w ⟨i,h⟩ else w ⟨0,hL⟩

theorem finiteParikh_eq_extend (w:Fin L→α) (hL:0<L) (t n:ℕ) (ht:t+n≤L) :
    finiteBlockParikh w t n=blockParikh (extendWord w hL) t n := by
  funext a
  unfold finiteBlockParikh blockParikh
  apply congrArg Finset.card
  apply Finset.ext
  intro j
  by_cases hj:j∈Finset.range n
  · have hlt:t+j<L := by have := Finset.mem_range.mp hj; omega
    constructor
    · intro h
      obtain ⟨_,he⟩:=Finset.mem_filter.mp h
      apply Finset.mem_filter.mpr
      exact ⟨hj,by simpa only [extendWord,dite_eq_left hlt] using he⟩
    · intro h
      obtain ⟨_,he⟩:=Finset.mem_filter.mp h
      apply Finset.mem_filter.mpr
      exact ⟨hj,by simpa only [extendWord,dite_eq_left hlt] using he⟩
  · simp only [Finset.mem_filter, hj, false_and]

theorem finite_delta_iff (w:Fin L→α) (hL:0<L) (t n m:ℕ)
    (ht:t+m*n≤L) (i j:Fin m) :
    blockDelta (prefixParikh (extendWord w hL)) t n i.val=
      blockDelta (prefixParikh (extendWord w hL)) t n j.val ↔
    finiteBlockParikh w (t+i.val*n) n=finiteBlockParikh w (t+j.val*n) n := by
  have hi : t+i.val*n+n≤L := by
    have H : (i.val+1)*n≤m*n := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,one_mul] at H
    omega
  have hj : t+j.val*n+n≤L := by
    have H : (j.val+1)*n≤m*n := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,one_mul] at H
    omega
  rw [finiteParikh_eq_extend w hL _ _ hi, finiteParikh_eq_extend w hL _ _ hj,
      blockDelta_eq_iff]

/-- The exact finite-word bound follows from a uniform additive prefix bound. -/
theorem finite_word_threshold_from_additive (hL:0<L) (m k:ℕ)
    (h : ∀ f:ℕ→(α→ℤ),
      (∃t n:ℕ,0<n∧t+m*n≤L∧∀i j:Fin m,blockDelta f t n i.val=blockDelta f t n j.val)∨
      (∃t n:ℕ,0<n∧t+k*n≤L∧Function.Injective (fun i:Fin k=>blockDelta f t n i.val)))
    (w:Fin L→α) : FiniteAbelianPower w m∨FiniteAbelianAntiPower w k := by
  rcases h (prefixParikh (extendWord w hL)) with ⟨t,n,hn,ht,hEq⟩|⟨t,n,hn,ht,hInj⟩
  · refine Or.inl ⟨t,n,hn,ht,?_⟩
    intro i j
    exact (finite_delta_iff w hL t n m ht i j).mp (hEq i j)
  · refine Or.inr ⟨t,n,hn,ht,?_⟩
    intro i j hEq
    exact hInj ((finite_delta_iff w hL t n k ht i j).mpr hEq)

end AbelianDichotomy
