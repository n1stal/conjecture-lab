import EcclesCombinatorialDefinitions
import Mathlib.Data.Nat.BitIndices
import Mathlib.Algebra.BigOperators.Intervals
import Lean.Elab.Tactic.Omega

/-! Working source, not a build receipt. The true colex weight, obtained by
counting set bits, obeys the exact discrete edge-isoperimetric recurrence. -/

namespace EcclesDimensionFree.Elem
open Finset
open scoped BigOperators

def bits (n : ℕ) : ℕ := n.bitIndices.length

def W (m : ℕ) : ℕ := ∑ j ∈ range m, bits j

theorem W_eq_colex (m : ℕ) : W m=colexWeight m := by
  unfold W colexWeight
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j<m := Finset.mem_range.mp hj
  have h : (range (m.log2+1)).filter (fun i => j.testBit i=true)=j.bitIndices.toFinset := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,List.mem_toFinset,Nat.mem_bitIndices]
    constructor
    · exact And.right
    · intro hi
      have hh := Nat.two_pow_le_of_mem_bitIndices (Nat.mem_bitIndices.mpr hi)
      have : i≤m.log2 := (Nat.le_log2 (by omega : m≠0)).mpr (by omega)
      exact ⟨by omega,hi⟩
  rw [h,List.toFinset_card_of_nodup Nat.bitIndices_nodup]
  rfl

@[simp] theorem bits_zero : bits 0=0 := by simp [bits]
@[simp] theorem bits_one : bits 1=1 := by simp [bits]
@[simp] theorem bits_double (a : ℕ) : bits (2*a)=bits a := by simp [bits]
@[simp] theorem bits_odd (a : ℕ) : bits (2*a+1)=bits a+1 := by simp [bits]
@[simp] theorem W_zero : W 0=0 := by simp [W]
@[simp] theorem W_one : W 1=0 := by simp [W]
theorem W_succ (m : ℕ) : W (m+1)=W m+bits m := Finset.sum_range_succ _ _

theorem W_double (m : ℕ) : W (2*m)=2*W m+m := by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [show 2*(m+1)=2*m+1+1 by omega,W_succ,W_succ,W_succ,ih,bits_double,bits_odd]
    omega

theorem W_odd (m : ℕ) : W (2*m+1)=W m+W (m+1)+m := by
  rw [W_succ (2*m),W_double,bits_double,W_succ]
  omega

/-- At odd/odd child sizes the two pairs are crossed; all recursive
arguments are strictly shorter regardless of which section is larger. -/
theorem colex_super (a b : ℕ) : W a+W b+min a b≤W (a+b) := by
  suffices H : ∀ N a b : ℕ, a+b=N → W a+W b+min a b≤W N by
    exact H (a+b) a b rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro a b hab
    subst N
    by_cases ha : a=0
    · simp [ha]
    by_cases hb : b=0
    · simp [hb]
    let i:=a/2
    let j:=b/2
    have H₀ : a=2*i ∨ a=2*i+1 := by dsimp [i]; omega
    have H₁ : b=2*j ∨ b=2*j+1 := by dsimp [j]; omega
    rcases H₀ with he|he <;> rcases H₁ with hf|hf
    · have h:=ih (i+j) (by omega) i j rfl
      rw [he,hf,show 2*i+2*j=2*(i+j) by omega,W_double,W_double,W_double]
      omega
    · have h:=ih (i+j) (by omega) i j rfl
      have h':=ih (i+(j+1)) (by omega) i (j+1) rfl
      rw [he,hf,show 2*i+(2*j+1)=2*(i+j)+1 by omega,W_odd (i+j), W_double i,W_odd j]
      rw [show i+(j+1)=(i+j)+1 by omega] at h'
      omega
    · have h:=ih (i+j) (by omega) i j rfl
      have h':=ih ((i+1)+j) (by omega) (i+1) j rfl
      rw [he,hf,show (2*i+1)+2*j=2*(i+j)+1 by omega,W_odd (i+j),W_odd i,W_double j]
      rw [show (i+1)+j=(i+j)+1 by omega] at h'
      omega
    · have h:=ih ((i+1)+j) (by omega) (i+1) j rfl
      have h':=ih (i+(j+1)) (by omega) i (j+1) rfl
      rw [he,hf,show 2*i+1+(2*j+1)=2*((i+j)+1) by omega,
        W_double ((i+j)+1),W_odd i,W_odd j]
      rw [show (i+1)+j=(i+j)+1 by omega] at h
      rw [show i+(j+1)=(i+j)+1 by omega] at h'
      omega

theorem colexWeight_super (a b : ℕ) :
    colexWeight a+colexWeight b+min a b≤colexWeight (a+b) := by
  simpa only [W_eq_colex] using colex_super a b

theorem bits_top (k t : ℕ) (ht : t<2^k) : bits (2^k+t)=bits t+1 := by
  induction k generalizing t with
  | zero=>
    have h:t=0 := by simpa using ht
    simp [h]
  | succ k ih=>
    let v:=t/2
    rw [pow_succ] at ht ⊢
    have hv : v<2^k := by dsimp [v]; omega
    have h:=ih v hv
    have he : t=2*v ∨ t=2*v+1 := by dsimp [v]; omega
    rcases he with he|he
    · rw [he,show 2^k*2+2*v=2*(2^k+v) by omega,bits_double,bits_double]
      exact h
    · rw [he,show 2^k*2+(2*v+1)=2*(2^k+v)+1 by omega,bits_odd,bits_odd]
      omega

theorem W_top (k t : ℕ) (ht : t≤2^k) : W (2^k+t)=W (2^k)+W t+t := by
  induction t with
  | zero=>simp
  | succ t ih=>
    have hh:=ih (by omega)
    rw [show 2^k+(t+1)=(2^k+t)+1 by omega,W_succ (2^k+t),W_succ t,hh,bits_top k t (by omega)]
    omega

theorem W_pow (k : ℕ) : 2*W (2^k)=k*2^k := by
  induction k with
  | zero=>simp
  | succ k ih=>
    calc
      2*W (2^(k+1))=2*(2*W (2^k)+2^k) := by
        rw [pow_succ,Nat.mul_comm (2^k) 2,W_double]
      _=2*(k*2^k)+2*2^k := by rw [←ih]; omega
      _=(k+1)*2^(k+1) := by rw [pow_succ,Nat.add_mul,Nat.one_mul,Nat.mul_comm (2^k) 2,Nat.mul_left_comm 2 k (2^k)]

#print axioms colexWeight_super
#print axioms W_top
end EcclesDimensionFree.Elem
