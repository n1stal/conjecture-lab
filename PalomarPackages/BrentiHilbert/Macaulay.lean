module
public import HilbertCore

@[expose] public section
open Polynomial Finset
namespace BrentiHilbert

/-- Brenti's twisted binomial difference in Theorem 2.5, equation (2). -/
noncomputable def macTerm (i a : ℕ) : ℚ[X] := B (i+1) (-1)-B (i+1) (-(a:ℤ)-1)

def MacaulayAt (d : ℕ) (P : ℚ[X]) : Prop :=
  ∃ m : ℕ→ℕ, (∀ i j,i≤j→j≤d→m j≤m i) ∧
    P=∑ i∈range (d+1),macTerm i (m i)

theorem macTerm_sum (i a : ℕ) :
    macTerm i a=∑ j∈range a,B i (-(j:ℤ)-1) := by
  unfold macTerm
  rw [show -(a:ℤ)-1=(-1:ℤ)-a by ring]
  rw [B_diff_down]
  apply sum_congr rfl
  intro j hj
  congr 1
  ring

theorem macTerm_add (i a b : ℕ) :
    macTerm i (a+b)=macTerm i a+shift (macTerm i b) (-(a:ℤ)) := by
  simp only [macTerm,shift_sub,shift_B,Nat.cast_add]
  rw [show (-1:ℤ)+ -↑a= -↑a-1 by ring,
      show (-↑b-1:ℤ)+ -↑a= -(↑a+↑b)-1 by ring]
  ring

@[simp] theorem macTerm_zero (i : ℕ) : macTerm i 0=0 := by simp [macTerm]

@[simp] theorem macTerm_zero_deg (a : ℕ) : macTerm 0 a=C (a:ℚ) := by
  rw [macTerm_sum]
  simp

theorem hockey_B (d : ℕ) (s : ℤ) : ∑ i∈range (d+1),B i s=B d (s+1) := by
  induction d with
  | zero => simp
  | succ d ih => rw [sum_range_succ,ih,B_pascal]; ring

theorem macTerm_const_sum (d a : ℕ) :
    (∑ i∈range (d+1),macTerm i a)=top d a := by
  simp only [macTerm_sum,top]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [hockey_B,sub_add_cancel]

theorem macaulay_split (d a : ℕ) (m : ℕ→ℕ) (h : m (d+1)=a)
    (ha : ∀i≤d,a≤m i) :
    (∑ i∈range (d+2),macTerm i (m i))=
      top (d+1) a+shift (∑ i∈range (d+1),macTerm i (m i-a)) (-(a:ℤ)) := by
  rw [← macTerm_const_sum,shift_sum]
  rw [show (∑ i∈range (d+2),macTerm i (m i))=
      (∑ i∈range (d+1),macTerm i (m i))+macTerm (d+1) a by rw [sum_range_succ,h],
      show (∑ i∈range (d+2),macTerm i a)=(∑ i∈range (d+1),macTerm i a)+macTerm (d+1) a by rw [sum_range_succ]]
  have he : ∀ i∈range (d+1),
      macTerm i (m i)=macTerm i a+shift (macTerm i (m i-a)) (-(a:ℤ)) := by
    intro i hi
    have hai:=ha i (by simpa using Nat.le_of_lt_succ (mem_range.mp hi))
    have hh : a+(m i-a)=m i := by omega
    conv_lhs => rw [←hh,macTerm_add]
  rw [sum_congr rfl he,sum_add_distrib]
  ring

theorem hilbertAt_iff_macaulay (d : ℕ) (P : ℚ[X]) :
    HilbertAt d P ↔ MacaulayAt d P := by
  induction d generalizing P with
  | zero =>
    constructor
    · rintro ⟨a,rfl⟩
      refine ⟨fun _=>a,by simp,by simp⟩
    · rintro ⟨m,hm,hP⟩
      exact ⟨m 0,by simpa using hP⟩
  | succ d ih =>
    constructor
    · rintro ⟨a,R,hR,hP⟩
      obtain ⟨r,hr,hEq⟩:=(ih R).mp hR
      let m : ℕ→ℕ:=fun i=>if i≤d then a+r i else a
      have hmLast : m (d+1)=a := by simp [m]
      have hmAbove : ∀ i≤d,a≤m i := by intro i hi; simp [m,hi]
      refine ⟨m,?_,?_⟩
      · intro i j hij hj
        by_cases hj' : j≤d
        · have hi' : i≤d := le_trans hij hj'
          simp [m,hi',hj',hr i j hij hj']
        · have hh : j=d+1 := by omega
          subst j
          rw [hmLast]
          by_cases hi':i≤d
          · exact hmAbove i hi'
          · have hiEq:i=d+1 := by omega
            simp [hiEq,hmLast]
      · rw [macaulay_split d a m hmLast hmAbove,hP,hEq]
        congr 2
        apply sum_congr rfl
        intro i hi
        have hi' : i≤d := Nat.le_of_lt_succ (mem_range.mp hi)
        simp [m,hi']
    · rintro ⟨m,hm,hP⟩
      let a:=m (d+1)
      let r : ℕ→ℕ:=fun i=>m i-a
      let R:=∑ i∈range (d+1),macTerm i (r i)
      have hR : HilbertAt d R := (ih R).mpr ⟨r,by
        intro i j hij hj
        exact Nat.sub_le_sub_right (hm i j hij (by omega)) _,rfl⟩
      refine ⟨a,R,hR,?_⟩
      rw [hP,macaulay_split d a m rfl]
      intro i hi
      exact hm i (d+1) (by omega) (le_refl _)

#print axioms hilbertAt_iff_macaulay
end BrentiHilbert
