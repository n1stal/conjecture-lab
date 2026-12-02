module
public import HilbertCore
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
open Polynomial Finset
namespace BrentiHilbert

noncomputable def signedPoly (d : ℕ) {P N : Type*} [Fintype P] [Fintype N]
    (s : P → ℕ) (t : N → ℕ) : ℚ[X] :=
    (∑ i : P, B d (s i)) - ∑ j : N, B d (t j)

structure GoodMass {P N : Type*} [Fintype P] [Fintype N]
    (s : P → ℕ) (t : N → ℕ) (a M : ℕ) : Prop where
  mass : Fintype.card P = Fintype.card N+a
  high : 60 ≤ a
  weight : ∑ j : N,t j ≤ ∑ i : P,s i
  negative : Fintype.card N ≤ 2*a
  spos : ∀ i,s i≤M
  tpos : ∀ j,t j≤M
  maxsq : M*M≤9*a

abbrev Tri (a : ℕ) := Σ i : Fin a, Fin i.val

def positiveNext {P : Type*} (s : P→ℕ) (a : ℕ) : (Σ i : P,Fin (s i)) ⊕ Tri a → ℕ
  | .inl z => a+z.2.val+1
  | .inr z => (a-z.2.val)

def negativeNext {N : Type*} (t : N→ℕ) (a : ℕ) (z : Σ j : N,Fin (t j)) : ℕ :=
  a+z.2.val+1

theorem tri_card (a : ℕ) : 2*Fintype.card (Tri a)=a*(a-1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [show (∑ i : Fin a, i.val) = ∑ i∈range a,i from Fin.sum_univ_eq_sum_range (fun j : ℕ => j) a]
  rw [mul_comm 2,Finset.sum_range_id_mul_two]

theorem tri_weight (a : ℕ) :
    3*(∑ z : Tri a, (a-z.2.val))=a*(a-1)*(a+1) := by
  rw [Fintype.sum_sigma]
  have hin : ∀ i : ℕ, i≤a → 2*(↑(∑ j∈range i,(a-j)):ℤ) = (i:ℤ)*(2*(a:ℤ)+1-i) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hia : i≤a := by omega
      rw [sum_range_succ,Nat.cast_add,Int.ofNat_sub hia,Nat.cast_succ,mul_add,ih hia]
      ring
  have hsum : ∀ b : ℕ,b≤a → 6*(↑(∑ i∈range b,∑ j∈range i,(a-j)):ℤ)
      =(b:ℤ)*((b:ℤ)-1)*(3*(a:ℤ)+2-b) := by
    intro b hb
    induction b with
    | zero => simp
    | succ b ih =>
      have hba : b≤a := by omega
      rw [sum_range_succ,Nat.cast_add,Nat.cast_succ,mul_add,ih hba]
      nlinarith only [hin b hba]
  have hchange : (∑ i : Fin a, ∑ j : Fin i.val, (a-j.val))=
      ∑ i∈range a,∑ j∈range i,(a-j) := by
    simp_rw [show ∀ i:ℕ, (∑ j:Fin i,(a-j.val))=∑ j∈range i,(a-j)
        from fun i=>Fin.sum_univ_eq_sum_range (fun j=>a-j) i]
    exact Fin.sum_univ_eq_sum_range (fun i=>∑ j∈range i,(a-j)) a
  rw [hchange]
  cases a with
  | zero => simp
  | succ a =>
    have h := hsum (a+1) (le_refl _)
    rw [Nat.succ_sub_one]
    push_cast at h
    exact_mod_cast (show (3:ℤ)*(↑(∑ i∈range (a+1),∑ j∈range i,(a+1-j)):ℤ)=
       (↑(a+1):ℤ)*(↑a)*(↑(a+1+1)) by push_cast; nlinarith only [h])

theorem signed_residual (d a : ℕ) {P N : Type*} [Fintype P] [Fintype N]
    (s : P→ℕ) (t : N→ℕ) (hm : Fintype.card P=Fintype.card N+a) :
    shift (signedPoly (d+1) s t-top (d+1) a) a =
    signedPoly d (positiveNext s a) (negativeNext t a) := by
  classical
  unfold signedPoly top
  rw [shift_sub,shift_sub,shift_sum,shift_sum,shift_sum]
  simp only [shift_B]
  have hp : ∀ i : P, B (d+1) ((s i:ℤ)+a)=B (d+1) a+∑ j:Fin (s i),B d ((a:ℤ)+j.val+1) := by
    intro i
    have h := B_diff_up d (a:ℤ) (s i)
    rw [← Fin.sum_univ_eq_sum_range] at h
    rw [add_comm (s i:ℤ)]
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have hn : ∀ j : N, B (d+1) ((t j:ℤ)+a)=B (d+1) a+∑ i:Fin (t j), B d ((a:ℤ)+i.val+1) := by
    intro j
    have h := B_diff_up d (a:ℤ) (t j)
    rw [← Fin.sum_univ_eq_sum_range] at h
    rw [add_comm (t j:ℤ)]
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have hc : ∀ i∈range a, B (d+1) (-(i:ℤ)+a)=B (d+1) a-∑ j:Fin i,B d ((a:ℤ)-j.val) := by
    intro i hi
    have h := B_diff_down d (a:ℤ) i
    rw [← Fin.sum_univ_eq_sum_range] at h
    rw [neg_add_eq_sub]
    exact eq_sub_of_add_eq (by rw [add_comm]; exact (sub_eq_iff_eq_add.mp h).symm)
  rw [sum_congr rfl (fun i _=>hp i),sum_congr rfl (fun j _=>hn j),sum_congr rfl hc]
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,card_range,nsmul_eq_mul,
    Fintype.sum_sum_type,Fintype.sum_sigma,positiveNext,negativeNext,Nat.cast_add,Nat.cast_one ]
  rw [hm]
  push_cast
  have htri : (∑ i ∈ range a,∑ j:Fin i,B d ((a:ℤ)-j.val))=
      ∑ i:Fin a,∑ j:Fin i.val,B d ((a-j.val:ℕ):ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i=>∑ j:Fin i,B d ((a:ℤ)-j.val)) a]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [Int.ofNat_sub (le_trans j.isLt.le i.isLt.le)]
  rw [htri]
  ring

end BrentiHilbert
