module
public import WangCycleArith
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Complex.Polynomial.Basic
@[expose] public section
noncomputable section
open Finset Set Polynomial
namespace WangRegular
variable {n:ℕ} [NeZero n]

theorem shift_root {f:ZMod n→ℂ} (hf:f≠0) {r:ℂ}
    (he:∀ x,f (x+1)=r*f x) : r^n=1 := by
  obtain ⟨x,hx⟩ : ∃ x,f x≠0 := by
    by_contra! h
    apply hf
    funext x
    exact h x
  have hpow : ∀ k:ℕ,f (x+k)=r^k*f x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [←add_assoc,he,ih,pow_succ]
      ring
  have hn:=hpow n
  rw [ZMod.natCast_self,add_zero] at hn
  exact mul_right_cancel₀ hx (by simpa using hn.symm)

theorem root_pair_cos {r:ℂ} (h:r^n=1) :
    ∃ j:ℕ,j<n ∧ r+r⁻¹ = ((2*Real.cos (2*Real.pi*j/n):ℝ):ℂ) := by
  obtain ⟨j,hj,hr⟩ := (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).eq_pow_of_pow_eq_one h
  refine ⟨j,hj,?_⟩
  rw [←hr,←Complex.exp_nat_mul]
  rw [show (j:ℂ)*(2*(Real.pi:ℂ)*Complex.I/n)=
        ((2*Real.pi*j/n:ℝ):ℂ)*Complex.I by push_cast;ring]
  rw [←Complex.exp_neg]
  push_cast
  rw [Complex.cos]
  ring

theorem periodic_eigenmode (f:ZMod n→ℂ) (t:ℝ) (hf:f≠0)
    (he:∀ x,f (x-1)+f (x+1)=(t:ℂ)*f x) :
    ∃ j:ℕ,j<n ∧ t=2*Real.cos (2*Real.pi*j/n) := by
  obtain ⟨s,hs⟩:=IsAlgClosed.exists_pow_nat_eq ((t:ℂ)^2-4) zero_lt_two
  let r:ℂ:=((t:ℂ)+s)/2
  have heq : r^2-(t:ℂ)*r+1=0 := by
    dsimp [r]
    linear_combination hs/4
  have hr0 : r≠0 := by intro hh; simp [hh] at heq
  have ht : (t:ℂ)=r+r⁻¹ := by
    apply (mul_left_inj' hr0).mp
    rw [add_mul,inv_mul_cancel₀ hr0]
    linear_combination -heq
  let w:ZMod n→ℂ:=fun x=>f (x+1)-r*f x
  by_cases hw:w=0
  · have hs : ∀ x,f (x+1)=r*f x := by
      intro x
      have hx := congrFun hw x
      exact sub_eq_zero.mp hx
    obtain ⟨j,hj,hc⟩:=root_pair_cos (shift_root hf hs)
    exact ⟨j,hj,Complex.ofReal_injective (ht.trans hc)⟩
  · have hs : ∀ x,w (x+1)=r⁻¹*w x := by
      intro x
      have hrec:=he (x+1)
      rw [add_sub_cancel_right] at hrec
      change f (x+1+1)-r*f (x+1)=r⁻¹*(f (x+1)-r*f x)
      rw [mul_sub,←mul_assoc,inv_mul_cancel₀ hr0,one_mul]
      rw [ht] at hrec
      linear_combination hrec
    obtain ⟨j,hj,hc⟩:=root_pair_cos (shift_root hw hs)
    rw [inv_inv,add_comm] at hc
    exact ⟨j,hj,Complex.ofReal_injective (ht.trans hc)⟩

#print axioms periodic_eigenmode
end WangRegular
