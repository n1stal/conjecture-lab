module
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic.Ring
@[expose] public section
namespace Mizzi

def next {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩

def alt (i : ℕ) : ℤ := if i % 2 = 0 then 1 else -1

theorem alt_zero : alt 0 = 1 := rfl
theorem alt_succ (i : ℕ) : alt (i+1) = -alt i := by
  unfold alt
  split_ifs <;> omega

def lbl (r : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => r i - lbl r i

theorem lbl_succ (r : ℕ → ℤ) (i : ℕ) : lbl r (i+1) = r i - lbl r i := rfl

def corr (b : ℤ) (i : ℕ) := if i % 2 = 0 then 0 else -b

theorem corr_succ (b : ℤ) (i : ℕ) : corr b i + corr b (i+1) = -b := by
  unfold corr
  split_ifs <;> omega

theorem labels (k : ℕ) (hk : k % 2 = 1) (r : ℕ → ℤ) :
    ∃ b : ℤ, (b = 0 ∨ b = 1) ∧ ∃ x : ℕ → ℤ,
      ∀ i : Fin k, x i.val + x (next (by omega : 0 < k) i).val = r i.val - b := by
  let c := lbl r k
  let b := c % 2
  let s := c / 2
  let x := fun i => lbl r i + alt i * s + corr b i
  have hb : b = 0 ∨ b = 1 := by dsimp [b]; omega
  have hxk : x k = x 0 := by
    dsimp [x, alt, corr]
    simp [hk, lbl]
    dsimp [c, b, s]
    omega
  refine ⟨b,hb,x,?_⟩
  intro i
  have hs : x i.val + x (i.val+1) = r i.val - b := by
    dsimp [x]
    rw [lbl_succ, alt_succ, neg_mul]
    have := corr_succ b i.val
    omega
  by_cases h : i.val+1=k
  · simpa [next,h,hxk] using hs
  · have : i.val+1<k := by omega
    simpa [next, Nat.mod_eq_of_lt this] using hs

theorem labels_no_shift (k : ℕ) (hk : k % 2 = 1) (r : ℕ → ℤ)
    (hc : lbl r k % 2 = 0) :
    ∃ x : ℕ → ℤ, ∀ i : Fin k,
      x i.val + x (next (by omega : 0 < k) i).val = r i.val := by
  let s := lbl r k / 2
  let x := fun i => lbl r i + alt i * s
  have hxk : x k = x 0 := by
    dsimp [x, alt]
    simp [hk, lbl]
    dsimp [s]
    omega
  refine ⟨x,?_⟩
  intro i
  have hs : x i.val + x (i.val+1) = r i.val := by
    dsimp [x]
    rw [lbl_succ, alt_succ, neg_mul]
    omega
  by_cases h : i.val+1=k
  · simpa [next,h,hxk] using hs
  · have : i.val+1<k := by omega
    simpa [next, Nat.mod_eq_of_lt this] using hs

theorem lbl_last_add (r : ℕ → ℤ) (k : ℕ) (hk : 0<k) (t : ℤ) :
    lbl (fun i => if i = k-1 then r i + t else r i) k = lbl r k + t := by
  have he (j : ℕ) (hj : j<k) : lbl (fun i => if i = k-1 then r i+t else r i) j = lbl r j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [lbl_succ,lbl_succ,ih (by omega)]
      have : j ≠ k-1 := by omega
      simp [this]
  have hk' : k=(k-1)+1 := by omega
  have hl := lbl_succ (fun i => if i = k-1 then r i+t else r i) (k-1)
  have hr := lbl_succ r (k-1)
  rw [←hk'] at hl hr
  rw [hl,hr,he _ (by omega)]
  simp
  ring
end Mizzi
