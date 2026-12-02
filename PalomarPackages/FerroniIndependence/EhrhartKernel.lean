module
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
@[expose] public section
open Finset
namespace FerroniIndependence

def K (D q j : ℕ) : ℕ := (q+D-j).choose D

theorem K_zero {D q j : ℕ} (hD : 0<D) (h : q<j) : K D q j=0 := by
  unfold K
  exact Nat.choose_eq_zero_of_lt (by omega)

theorem K_step (A B q j : ℕ) (hB : 0<B) (hj : j<B) :
  (q+A+1)*K (A+B) q (j+1) =
    (j+A+2)*K (A+B+1) q (j+1)+(B-j-1)*K (A+B+1) q (j+2) := by
  by_cases hq : q<j+1
  · rw [K_zero (by omega) hq, K_zero (by omega) hq,
      K_zero (by omega) (by omega : q<j+2)]
    simp
  have hq' : j+1≤q := by omega
  let s := q-j-1
  have hs : q=s+j+1 := by dsimp [s]; omega
  unfold K
  rw [show q+(A+B)-(j+1)=s+(A+B) by omega,
      show q+(A+B+1)-(j+1)=s+(A+B)+1 by omega,
      show q+(A+B+1)-(j+2)=s+(A+B) by omega]
  rw [Nat.choose_succ_succ']
  have hc := Nat.choose_succ_right_eq (s+(A+B)) (A+B)
  rw [show s+(A+B)-(A+B)=s by omega] at hc
  have hh : j+A+2+(B-j-1)=A+B+1 := by omega
  calc
    _ = (j+A+2)*(s+(A+B)).choose (A+B) + (s+(A+B)).choose (A+B)*s := by rw [hs]; ring
    _ = (j+A+2)*(s+(A+B)).choose (A+B) + (s+(A+B)).choose (A+B+1)*(A+B+1) := by rw [hc]
    _ = _ := by rw [← hh]; ring

def fc (A B j : ℕ) : ℕ := (A+1).choose (j+1) * (B-1).choose j

theorem fc_step (A B j : ℕ) (hj : j<B) :
  (A+1)*fc (A+1) B j =
    (j+A+2)*fc A B j + (if j=0 then 0 else (B-j)*fc A B (j-1)) := by
  by_cases hz : j=0
  · subst j
    simp [fc,Nat.choose_one_right]
    ring
  have hjp : 0<j := by omega
  rcases lt_or_ge (A+1) j with h | h
  · simp [fc, hz, Nat.choose_eq_zero_of_lt (by omega : A+1<j+1),
      Nat.choose_eq_zero_of_lt (by omega : A+1<j-1+1),
      Nat.choose_eq_zero_of_lt (by omega : A+2<j+1)]
  unfold fc
  rw [ite_eq_right hz,show j-1+1=j by omega,Nat.choose_succ_succ']
  have h1 : (B-j)*(B-1).choose (j-1)=j*(B-1).choose j := by
    have hh := Nat.choose_succ_right_eq (B-1) (j-1)
    rw [show j-1+1=j by omega,show B-1-(j-1)=B-j by omega] at hh
    rw [Nat.mul_comm,Nat.mul_comm j,hh]
  have h2 := Nat.choose_succ_right_eq (A+1) j
  have hh : A+1=j+(A+1-j) := by omega
  have hf : (A+1)*(A+1).choose j =
      j*(A+1).choose j+(j+1)*(A+1).choose (j+1) := by
    calc
      _ = (j+(A+1-j))*(A+1).choose j := congrArg (fun x => x*(A+1).choose j) hh
      _ = j*(A+1).choose j+(A+1).choose j*(A+1-j) := by ring
      _ = _ := by rw [← h2]; ring
  calc
    _ = ((A+1)*(A+1).choose j+(A+1)*(A+1).choose (j+1))*(B-1).choose j := by ring
    _ = (j*(A+1).choose j+((j+1)+(A+1))*(A+1).choose (j+1))*(B-1).choose j := by
      rw [hf]
      ring
    _ = _ := by rw [show (B-j)*((A+1).choose j*(B-1).choose (j-1))=(A+1).choose j*((B-j)*(B-1).choose (j-1)) by ring,h1]; ring

theorem shift_sum (B : ℕ) (g h : ℕ → ℕ) (hB : 0<B) (hg : g (B-1)=0) :
  (∑ j ∈ range B, g j * h (j+1)) =
    ∑ j ∈ range B, (if j=0 then 0 else g (j-1))*h j := by
  obtain ⟨b,rfl⟩ : ∃ b, B=b+1 := ⟨B-1,by omega⟩
  rw [sum_range_succ,sum_range_succ']
  simp only [Nat.succ_ne_zero,Nat.add_one_sub_one, ite_false,ite_true,zero_mul,add_zero] at hg ⊢
  simp [hg]

theorem shifted_binomial (A B q : ℕ) (hB : 0<B) :
  (q+A).choose A * (q+B-1).choose B =
    ∑ j ∈ range B, fc A B j * K (A+B) q (j+1) := by
  induction A with
  | zero =>
    simp only [Nat.add_zero,Nat.choose_zero_right,one_mul,zero_add]
    rw [sum_eq_single 0]
    · simp [fc,K]
    · intro j hj hj0
      simp [fc,Nat.choose_eq_zero_of_lt (by omega : 1<j+1)]
    · intro h
      exact False.elim (h (mem_range.mpr hB))
  | succ A ih =>
    have hpos : 0<A+1 := by omega
    apply Nat.mul_left_cancel hpos
    have hc := Nat.choose_succ_right_eq (q+A+1) A
    -- express next binomial via n increment rather than k at fixed n
    have hc' := Nat.add_one_mul_choose_eq (q+A) A
    rw [show q+A+1=(q+A)+1 by rfl] at hc'
    have hl : (A+1)*((q+(A+1)).choose (A+1)*(q+B-1).choose B) =
      (q+A+1)*((q+A).choose A*(q+B-1).choose B) := by
      rw [show q+(A+1)=q+A+1 by omega]
      rw [← mul_assoc,mul_comm (A+1),← hc',mul_assoc]
    rw [hl,ih,mul_sum,mul_sum]
    simp_rw [show A+1+B=A+B+1 by omega]
    have ht : (∑ j ∈ range B, (q+A+1)*(fc A B j*K (A+B) q (j+1))) =
      (∑ j ∈ range B, (j+A+2)*fc A B j*K (A+B+1) q (j+1)) +
      (∑ j ∈ range B, (B-j-1)*fc A B j*K (A+B+1) q (j+2)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      rw [show (q+A+1)*(fc A B j*K (A+B) q (j+1))=fc A B j*((q+A+1)*K (A+B) q (j+1)) by ring,K_step A B q j hB (mem_range.mp hj)]
      ring
    rw [ht]
    have hshift := shift_sum B (fun j => (B-j-1)*fc A B j)
      (fun j => K (A+B+1) q (j+1)) hB (by simp [show B-(B-1)-1=0 by omega])
    simp only [show ∀ j:ℕ, j+1+1=j+2 by omega] at hshift
    rw [hshift,← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [← add_mul]
    have hfc := fc_step A B j (mem_range.mp hj)
    rw [← mul_assoc,hfc]
    by_cases hz : j=0
    · simp [hz]
    · simp only [ite_eq_right hz,show B-(j-1)-1=B-j by omega]

#print axioms shifted_binomial
end FerroniIndependence
