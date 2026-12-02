module
public import FMPFreeCount
@[expose] public section
open Finset Polynomial FMP FMPAlgebra
namespace FMPInverse
noncomputable section
open scoped Classical

def freePolynomial (L M:ℕ→ℕ)(r n:ℕ):ℚ[X] :=
    ∑ i:Fin (n-1), if r ≤ i.val then C (Rvector (uL L) (mM M r) (L 0+1) r (n-1) i) *
      rowPolynomial ((r:ℤ)-i.val-1) (L (i.val+1)-1) else 0

def fixedPolynomial (L M:ℕ→ℕ)(r n:ℕ):ℚ[X] :=
    ∑ i:Fin (n-1), if i.val<r then C (Rvector (uL L) (mM M r) (L 0+1) r (n-1) i) *
      rowPolynomial ((r:ℤ)-i.val-1) (L (i.val+1)-1) else 0

theorem rowPolynomial_coeff (p:ℤ)(d k:ℕ):
    (rowPolynomial p d).coeff k=if k≤d then signedChoose p (d-k) else 0 := by
  unfold rowPolynomial
  simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow]
  by_cases h:k≤d
  · rw [sum_eq_single k]
    · simp [h]
    · intro j hj hne; simp [Ne.symm hne]
    · intro hc; exact (hc (mem_range.mpr (by omega))).elim
  · rw [ite_eq_right h,sum_eq_zero]
    intro j hj
    have hlt:=mem_range.mp hj
    have hne:k≠j:=by omega
    simp [hne]

theorem rowPolynomial_free_coeff (L:ℕ→ℕ)(K r i k:ℕ)
    (hi:r ≤ i)(hL:0<L (i+1))(hK:L (i+1)<K):
    (rowPolynomial ((r:ℤ)-i-1) (L (i+1)-1)).coeff k =
      Ventry (uL L) K r (k+1) i := by
  rw [rowPolynomial_coeff]
  unfold Ventry uL
  rw [ite_eq_left hi,card_weakSeq _ _ _ _ hK]
  by_cases hk:k+1≤L (i+1)
  · rw [ite_eq_left (by omega),ite_eq_left hk]
    have he := signedChoose_negative (i-r) 0 (L (i+1)-1-k) 0
    have hP : (0:ℤ)-↑(i-r)-↑(0:ℕ)-1=(r:ℤ)-i-1 := by push_cast [Nat.cast_sub hi];ring
    rw [hP] at he
    rw [he]
    have hTop : ((i-r:ℕ):ℚ)+(0:ℕ)+(L (i+1)-1-k:ℕ)-(0:ℤ) =
        ((L (i+1)-(k+1)+(i-r):ℕ):ℚ) := by
      push_cast [Nat.cast_sub (show 1≤L (i+1) by omega),Nat.cast_sub (show k≤L (i+1)-1 by omega),
        Nat.cast_sub hk, Nat.cast_sub hi]
      ring
    rw [hTop,Ring.choose_natCast]
    rw [show L (i+1)-1-k=L (i+1)-(k+1) by omega,Nat.choose_symm_add]
  · rw [ite_eq_right (by omega),ite_eq_right hk]
    simp

theorem tail_sum_idx (L M:ℕ→ℕ)(r n j:ℕ)(hL:Antitone L)(hn:r+2≤n)(hj:0<j):
    (∑ i:Fin (n-1), if r ≤ i.val then
      (Fintype.card (Survivor (fun k=>uL L (r+k)) (fun k=>mM M r (r+k)) j (i.val-r) (L 0+1)):ℚ)
      else 0) =
      if j≤L (r+1) then ((tailFam L r n j).card:ℚ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i=> if r ≤ i then
      (Fintype.card (Survivor (fun k=>uL L (r+k)) (fun k=>mM M r (r+k)) j (i-r) (L 0+1)):ℚ) else 0)]
  have he : n-1 = r+(n-(r+2)+1):=by omega
  rw [he,sum_range_add]
  have hz:(∑x∈range r,if r≤x then
      (Fintype.card (Survivor (fun k=>uL L (r+k)) (fun k=>mM M r (r+k)) j (x-r) (L 0+1)):ℚ) else 0)=0 := by
    apply sum_eq_zero
    intro x hx
    simp [not_le.mpr (mem_range.mp hx)]
  rw [hz,zero_add]
  have hs : ∀len∈range (n-(r+2)+1),
      (if r≤r+len then
      (Fintype.card (Survivor (fun k=>uL L (r+k)) (fun k=>mM M r (r+k)) j (r+len-r) (L 0+1)):ℚ) else 0)=
      (Fintype.card (Survivor (fun k=>uL L (r+k)) (fun k=>mM M r (r+k)) j len (L 0+1)):ℚ) := by
    intro len _
    simp
  rw [sum_congr rfl hs]
  by_cases hjL:j≤L (r+1)
  · rw [ite_eq_left hjL]
    have hcast := congrArg (fun x:ℕ=>(x:ℚ)) (tailFiber_sum L r n j)
    push_cast at hcast
    rw [← hcast]
    apply sum_congr rfl
    intro len hl
    rw [survivorTail_card L M r n j len hL hj hjL (by have :=mem_range.mp hl;omega)]
  · rw [ite_eq_right hjL,sum_eq_zero]
    intro len hl
    rw [survivorTooLarge_card L M r j len (by omega)]
    simp

theorem freePolynomial_coeff (L M:ℕ→ℕ)(r n k:ℕ)(hL:Antitone L)(hn:r+2≤n)
    (hpos:∀i<n,0<L i):
    (freePolynomial L M r n).coeff k =
      if k+1≤L (r+1) then ((tailFam L r n (k+1)).card:ℚ) else 0 := by
  unfold freePolynomial
  rw [finsetSum_coeff]
  have he : ∀i:Fin (n-1),
      (if r ≤ i.val then C (Rvector (uL L) (mM M r) (L 0+1) r (n-1) i) *
        rowPolynomial ((r:ℤ)-i.val-1) (L (i.val+1)-1) else 0).coeff k =
      Rvector (uL L) (mM M r) (L 0+1) r (n-1) i *
        Ventry (uL L) (L 0+1) r (k+1) i.val := by
    intro i
    by_cases hr:r ≤ i.val
    · rw [ite_eq_left hr,coeff_C_mul,rowPolynomial_free_coeff L (L 0+1) r i.val k hr
          (hpos _ (by have :=i.isLt;omega)) (by have :=hL (show 0 ≤ i.val+1 by omega);omega)]
    · simp [hr,Ventry]
  rw [sum_congr rfl (fun i _=>he i),free_R_sum]
  · exact tail_sum_idx L M r n (k+1) hL hn (by omega)
  · intro a b hab
    exact hL (show a+1≤b+1 by omega)
  · intro i hi
    simp [mM,not_lt.mpr hi]

theorem freePolynomial_eval (L M:ℕ→ℕ)(r n:ℕ)(hL:Antitone L)(hn:r+2≤n)
    (hpos:∀i<n,0<L i)(x:ℝ):
    realEval (freePolynomial L M r n) x=freeTail L r n x := by
  have he : freePolynomial L M r n =
      ∑ k∈range (L (r+1)), C (((tailFam L r n (k+1)).card):ℚ)*X^k := by
    ext k
    rw [freePolynomial_coeff L M r n k hL hn hpos]
    simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow]
    by_cases hk:k+1≤L (r+1)
    · rw [ite_eq_left hk,sum_eq_single k]
      · simp
      · intro j hj hne; simp [Ne.symm hne]
      · intro h; exact (h (mem_range.mpr (by omega))).elim
    · rw [ite_eq_right hk,sum_eq_zero]
      intro j hj
      have hlt:=mem_range.mp hj
      have hne:k≠j:=by omega
      simp [hne]
  rw [he,realEval_sum]
  simp_rw [realEval_mul,realEval_C,realEval_pow,realEval_X]
  unfold freeTail
  push_cast
  rfl

#print axioms freePolynomial_eval
end
end FMPInverse
