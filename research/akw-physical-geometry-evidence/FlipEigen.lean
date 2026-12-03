module
public import GramNormal
import Mathlib.Tactic.NormNum
@[expose] public section
open Finset Matrix Polynomial
open scoped Kronecker ComplexConjugate ComplexOrder
namespace HildebrandPhysical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def sgnPair (p : ι × ι) : ℂ := if p.1 ≤ p.2 then 1 else -1
def offPair (p : ι × ι) : ℂ := if p.1 = p.2 then 0 else 1
def mirrorBasis : Matrix (ι × ι) (ι × ι) ℂ :=
  diagonal sgnPair + swap * diagonal offPair

theorem right_mirror {ζ : Type*} (A : Matrix ζ (ι×ι) ℂ)
    (p : ζ) (q : ι×ι) :
    (A*(mirrorBasis (ι:=ι))) p q = A p q * sgnPair q + A p q.swap * offPair q := by
  rw [mirrorBasis,Matrix.mul_add,← Matrix.mul_assoc]
  simp [Matrix.mul_diagonal,mul_swap]

theorem mirror_entry (p q : ι×ι) :
    (mirrorBasis (ι:=ι)) p q = (if p=q then sgnPair q else 0) +
      (if q=p.swap then offPair q else 0) := by
  simp [mirrorBasis,Matrix.mul_diagonal,Matrix.diagonal_apply,swap,ite_mul]
  split <;> simp_all

theorem mirror_square :
    (mirrorBasis (ι:=ι)) * mirrorBasis =
      diagonal (fun p : ι×ι => if p.1=p.2 then (1:ℂ) else 2) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [right_mirror,mirror_entry,mirror_entry]
  by_cases h : i=j
  · subst j; by_cases hk : i=k <;> by_cases hl : i=l <;>
      simp_all [sgnPair,offPair,Matrix.diagonal_apply,eq_comm]
  · by_cases e : (i,j)=(k,l)
    · cases e
      rcases lt_or_gt_of_ne h with hij|hji <;>
        simp_all [sgnPair,offPair,Matrix.diagonal_apply,ne_of_lt,ne_of_gt] <;> norm_num
    · by_cases f : (j,i)=(k,l)
      · cases f
        rcases lt_or_gt_of_ne h with h'|h' <;>
          simp_all [sgnPair,offPair,Matrix.diagonal_apply,ne_of_lt,ne_of_gt,Prod.mk.injEq,h'.le,not_le.mpr h']
      · have e1 : ¬(i=k ∧ j=l) := by simpa using e
        have f1 : ¬(j=k ∧ i=l) := by simpa using f
        have e2 : ¬(k=i ∧ l=j) := by simpa [eq_comm] using e1
        have f2 : ¬(k=j ∧ l=i) := by simpa [eq_comm] using f1
        have e3 : ¬(l=j ∧ k=i) := fun a => e2 ⟨a.2,a.1⟩
        have f3 : ¬(i=l ∧ j=k) := fun a => f1 ⟨a.2,a.1⟩
        simp only [Prod.swap,Matrix.diagonal_apply,Prod.mk.injEq, e1,e2,e3, f1,f2,f3, ↓reduceIte,zero_add, zero_mul]

theorem mirror_det_ne : (mirrorBasis (ι:=ι)).det ≠ 0 := by
  have he := congrArg Matrix.det (mirror_square (ι:=ι))
  rw [Matrix.det_mul,Matrix.det_diagonal] at he
  have hp : (∏ p : ι×ι, (if p.1=p.2 then (1:ℂ) else 2)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.2; intro p _; split <;> norm_num
  intro h; rw [h,zero_mul] at he; exact hp he.symm

theorem flip_eigenbasis (s : ι → ℂ) :
    weightedSwap s * mirrorBasis =
    mirrorBasis * diagonal (fun q : ι×ι => sgnPair q * (s q.1*s q.2)) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [right_mirror,Matrix.mul_diagonal,mirror_entry]
  by_cases e : (i,j)=(k,l)
  · cases e
    rcases lt_trichotomy i j with hij|hij|hij
    · simp [weightedSwap, sgnPair, offPair,ne_of_lt hij,ne_of_gt hij,le_of_lt hij]
    · subst j; simp [weightedSwap,sgnPair,offPair]
    · simp [weightedSwap,sgnPair,offPair,ne_of_lt hij,ne_of_gt hij,not_le_of_gt hij]
  · by_cases f : (j,i)=(k,l)
    · cases f
      rcases lt_trichotomy i j with hij|hij|hij
      · simp [weightedSwap,sgnPair,offPair,ne_of_lt hij,ne_of_gt hij, not_le_of_gt hij,mul_comm]
      · subst j; simp at e
      · simp [weightedSwap,sgnPair,offPair,ne_of_lt hij,ne_of_gt hij,le_of_lt hij,mul_comm]
    · have e1 : ¬(i=k ∧ j=l) := by simpa using e
      have f1 : ¬(j=k ∧ i=l) := by simpa using f
      have e2 : ¬(k=i ∧ l=j) := by simpa [eq_comm] using e1
      have f2 : ¬(k=j ∧ l=i) := by simpa [eq_comm] using f1
      have e3 : ¬(l=j ∧ k=i) := fun a => e2 ⟨a.2,a.1⟩
      have f3 : ¬(i=l ∧ j=k) := fun a => f1 ⟨a.2,a.1⟩
      simp only [weightedSwap,Prod.swap,Prod.mk.injEq,e1,e2,e3,f1,f2,f3, ↓reduceIte,zero_add,zero_mul]

theorem flip_charpoly (s : ι → ℂ) :
    (weightedSwap s).charpoly =
      ∏ q : ι×ι, (X-C (sgnPair q * (s q.1*s q.2))) := by
  rw [Matrix.charpoly_eq_of_mul_eq_mul mirror_det_ne (flip_eigenbasis s),Matrix.charpoly_diagonal]

end
end HildebrandPhysical




