module

public import PancakeEnergy
public import Mathlib.Data.Fin.Rev

@[expose] public section

-- These six options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Pancake
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
variable {m n : ℕ} [NeZero m]

def singleCharge (x : Fin n) (c : ZMod m) : Fin n → ZMod m :=
  fun i => if i=x then c else 0

@[simp] theorem chargeSum_single (x : Fin n) (c : ZMod m)
    (p : Equiv.Perm (Fin n)) (k : Fin n) :
    chargeSum (singleCharge x c) p k = if (p x).val ≤ k.val then c else 0 := by
  unfold chargeSum singleCharge
  rw [Finset.sum_eq_single x]
  · simp
  · intro i hi hix
    simp [hix]
  · simp

def onePosLap (c : ℝ) (v : Fin n → ℂ) (p : Fin n) : ℂ :=
  ∑ k : Fin n, if p.val ≤ k.val then
    v p - (c:ℂ) * v (reverseAt k p) else 0

/-- A true one-charge sector of the full graph acts on a function of the charged
label's position by the natural one-position matrix. -/
theorem onePos_intertwine (x : Fin n) (r : ZMod m) (v : Fin n → ℂ)
    (p : Equiv.Perm (Fin n)) :
    sectorLap (singleCharge x r) (fun q => v (q x)) p =
      onePosLap (root r).re v (p x) := by
  unfold sectorLap onePosLap
  apply sum_congr rfl
  intro k hk
  rw [chargeSum_single]
  simp only [Equiv.trans_apply, reversePerm_apply]
  by_cases h : (p x).val ≤ k.val
  · simp [h]
  · have hgt : k.val < (p x).val := Nat.lt_of_not_ge h
    have hfix : reverseAt k (p x) = p x := Fin.ext (reverseAt_val_gt k _ hgt)
    simp [h,hfix]

/-- Actual color-position Schreier state and its prefix action. -/
def SchreierState (m n : ℕ) := Fin n × ZMod m

def schreierFlip (k : Fin n) (e : ZMod m) (s : SchreierState m n) : SchreierState m n :=
  (reverseAt k s.1, s.2 + if s.1.val ≤ k.val then e else 0)

def project (x : Fin n) (g : Deck m n) : SchreierState m n := (g.pos x,g.color x)

@[simp] theorem project_flip (x k : Fin n) (e : ZMod m) (g : Deck m n) :
    project x (g.flip k e) = schreierFlip k e (project x g) := rfl

def schreierLap (f : SchreierState m n → ℂ) (s : SchreierState m n) : ℂ :=
  ∑ k : Fin n, (f s - (f (schreierFlip k 1 s) + f (schreierFlip k (-1) s))/2)

theorem schreierPull_lap (x : Fin n) (f : SchreierState m n → ℂ) (g : Deck m n) :
    lap (fun h => f (project x h)) g = schreierLap f (project x g) := by
  simp [lap,schreierLap]

def schreierChar (r : ZMod m) (v : Fin n → ℂ) (s : SchreierState m n) : ℂ :=
  root (r*s.2)*v s.1

theorem schreierChar_lap (r : ZMod m) (v : Fin n → ℂ) (s : SchreierState m n) :
    schreierLap (schreierChar r v) s = schreierChar r (onePosLap (root r).re v) s := by
  unfold schreierLap schreierChar onePosLap
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  by_cases h : s.1.val ≤ k.val
  · simp only [schreierFlip,h,ite_true,mul_add,mul_one,mul_neg,root_add]
    have ha := root_average r
    calc
      _ = root (r*s.2)*(v s.1 - ((root r + root (-r))/2)*v (reverseAt k s.1)) := by ring
      _ = _ := by rw [ha]
  · have hfix : reverseAt k s.1 = s.1 := Fin.ext (reverseAt_val_gt k _ (Nat.lt_of_not_ge h))
    simp [schreierFlip,h,hfix]


/-- Reversed-index representation of the exact one-charge operator D-cH,
where D_ii=i+1 and H_ij=1 iff i+j>=n-1 in zero-based indexing. -/
def naturalMat (c : ℝ) (v : Fin n → ℂ) (i : Fin n) : ℂ :=
  ((i.val+1 : ℕ):ℂ)*v i - (c:ℂ)*∑ j : Fin n, if n-1 ≤ i.val+j.val then v j else 0

theorem revOnePos_eq_sum (c : ℝ) (v : Fin n → ℂ) (i : Fin n) :
    onePosLap c (fun p => v p.rev) i.rev =
      ∑ j : Fin n, if n-1 ≤ i.val+j.val then v i - (c:ℂ)*v j else 0 := by
  unfold onePosLap
  simp only [Fin.rev_rev]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_bij (fun k hk => (reverseAt k i.rev).rev)
  · intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    rw [Fin.val_rev, reverseAt_val_le _ _ hk, Fin.val_rev]
    omega
  · intro a ha b hb h
    simp only [mem_filter, mem_univ, true_and] at ha hb
    have hh := congrArg Fin.rev h
    simp only [Fin.rev_rev] at hh
    have he := congrArg Fin.val hh
    rw [reverseAt_val_le _ _ ha, reverseAt_val_le _ _ hb] at he
    apply Fin.ext
    omega
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    let k : Fin n := ⟨i.rev.val+(n-(j.val+1)), by
      rw [Fin.val_rev]
      omega⟩
    have hk : i.rev.val ≤ k.val := by
      dsimp [k]
      omega
    refine ⟨k, by simpa only [mem_filter, mem_univ, true_and] using hk, ?_⟩
    apply Fin.ext
    rw [Fin.val_rev, reverseAt_val_le _ _ hk]
    dsimp [k]
    omega
  · intro k hk
    rfl

theorem revOnePos_natural (c : ℝ) (v : Fin n → ℂ) (i : Fin n) :
    onePosLap c (fun p => v p.rev) i.rev = naturalMat c v i := by
  rw [revOnePos_eq_sum]
  unfold naturalMat
  have hset : (Finset.univ.filter (fun j : Fin n => n-1 ≤ i.val+j.val)) = Finset.Ici i.rev := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
    change n-1 ≤ i.val+j.val ↔ i.rev.val ≤ j.val
    rw [Fin.val_rev]
    omega
  rw [← Finset.sum_filter, ← Finset.sum_filter, hset, sum_sub_distrib, ← mul_sum, sum_const, Fin.card_Ici]
  have hcard : n-i.rev.val=i.val+1 := by rw [Fin.val_rev]; omega
  rw [hcard, nsmul_eq_mul]

end
end Pancake
