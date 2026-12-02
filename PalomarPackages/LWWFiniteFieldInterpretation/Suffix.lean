module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.NormNum
@[expose] public section

namespace LWWField
open Finset
open scoped BigOperators
variable {E X:Type*}
noncomputable section
open Classical

def suffixOK (P:E→X→Prop) {k:ℕ} (x:Fin k→X)(e:E)(l:ℕ) : Prop :=
  ∀i:Fin k, k≤i.val+l → P e (x i)

theorem suffixOK_mono {P:E→X→Prop}{k:ℕ}{x:Fin k→X}{e:E}{a b:ℕ}
    (hab:a≤b)(h:suffixOK P x e b) : suffixOK P x e a := by
  intro i hi; exact h i (by omega)

theorem suffixOK_zero (P:E→X→Prop){k:ℕ}(x:Fin k→X)(e:E) : suffixOK P x e 0 := by
  intro i hi; omega

def suffixChoices (P:E→X→Prop){k:ℕ}(x:Fin k→X)(e:E) : Finset ℕ :=
  (range (k+1)).filter (suffixOK P x e)

theorem suffixChoices_nonempty (P:E→X→Prop){k:ℕ}(x:Fin k→X)(e:E) :
    (suffixChoices P x e).Nonempty := ⟨0,by simp [suffixChoices,suffixOK_zero]⟩

def suffixLength (P:E→X→Prop){k:ℕ}(x:Fin k→X)(e:E) : ℕ :=
  (suffixChoices P x e).max' (suffixChoices_nonempty P x e)

theorem suffixLength_le (P:E→X→Prop){k:ℕ}(x:Fin k→X)(e:E) :
    suffixLength P x e≤k := by
  have h := max'_mem (suffixChoices P x e) (suffixChoices_nonempty P x e)
  have hl := (mem_filter.mp h).1
  exact Nat.le_of_lt_succ (mem_range.mp hl)

theorem suffixOK_iff_le (P:E→X→Prop){k:ℕ}(x:Fin k→X)(e:E)(l:ℕ)(hl:l≤k) :
    suffixOK P x e l ↔ l≤suffixLength P x e := by
  constructor
  · intro h
    apply le_max'
    simp [suffixChoices,hl,h,Nat.lt_succ_of_le]
  · intro h
    have hm := max'_mem (suffixChoices P x e) (suffixChoices_nonempty P x e)
    exact suffixOK_mono h (mem_filter.mp hm).2

theorem fin_range_sum (n:ℕ)(f:ℕ→ℤ) : (∑ i:Fin n,f i.val)=∑ i∈range n,f i := by
  rw [Finset.sum_fin_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  rw [dite_eq_left (mem_range.mp hi)]

theorem alternating_sum (n:ℕ) :
    (∑ l∈range (n+1),(-1:ℤ)^l)=if Even n then 1 else 0 := by
  rw [←fin_range_sum]
  rw [Fin.sum_neg_one_pow]
  by_cases h:Even n
  · have hn : ¬Even (n+1) := fun he => (Nat.even_add_one.mp he) h
    simp only [ite_eq_right hn,ite_eq_left h]
  · have hn : Even (n+1) := Nat.even_add_one.mpr h
    simp only [ite_eq_left hn,ite_eq_right h]

theorem suffix_sum (P:E→X→Prop){k:ℕ}(x:Fin k→X)(e:E) :
    (∑ l : Fin (k+1),if suffixOK P x e l.val then (-1:ℤ)^l.val else 0) =
      if Even (suffixLength P x e) then 1 else 0 := by
  rw [show (∑ l : Fin (k+1),if suffixOK P x e l.val then (-1:ℤ)^l.val else 0)
      = ∑ l∈range (k+1),if suffixOK P x e l then (-1:ℤ)^l else 0 from
        fin_range_sum (k+1) (fun l=>if suffixOK P x e l then (-1:ℤ)^l else 0)]
  have he : (range (k+1)).filter (suffixOK P x e)=range (suffixLength P x e+1) := by
    ext l
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨hl,hs⟩
      exact Nat.lt_succ_of_le ((suffixOK_iff_le P x e l (Nat.le_of_lt_succ hl)).mp hs)
    · intro hl
      have hl':=Nat.le_of_lt_succ hl
      exact ⟨Nat.lt_succ_of_le (hl'.trans (suffixLength_le P x e)),
        (suffixOK_iff_le P x e l (hl'.trans (suffixLength_le P x e))).mpr hl'⟩
  rw [←sum_filter,he,alternating_sum]

end
end LWWField
