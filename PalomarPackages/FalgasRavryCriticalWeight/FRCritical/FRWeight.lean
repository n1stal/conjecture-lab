module

public import FRCritical.FRTrim
public import FRCritical.FRStaircase
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

namespace FalgasRavry
open Finset
variable {α : Type*} [DecidableEq α]

lemma power_tangent (k : ℕ) {x L : ℝ} (hx : 0≤x) (hL : 0≤L) :
    ((k:ℝ)+1)*L^k*x ≤ x^(k+1)+(k:ℝ)*L^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hi := mul_le_mul_of_nonneg_right ih hx
    have hh := mul_nonneg (mul_nonneg (show 0≤(k:ℝ)+1 by positivity)
      (pow_nonneg hL k)) (sq_nonneg (x-L))
    simp only [Nat.cast_succ,pow_succ] at hi ⊢
    nlinarith only [hi,hh]

lemma choose_tangent (k n : ℕ) {L:ℝ} (hL : 0≤L) :
    ((k:ℝ)+1)*L^k*(n-k:ℝ) - (k:ℝ)*L^(k+1) ≤
      ((k+1).factorial:ℝ)*(n.choose (k+1):ℝ) := by
  let x : ℝ := (n + 1 - (k+1) : ℕ)
  have hxl : (n:ℝ)-(k:ℝ) ≤ x := by
    dsimp [x]; rw [Nat.add_sub_add_right]
    by_cases hk : k≤n
    · rw [Nat.cast_sub hk]
    · have hkn : n≤k := by omega
      rw [Nat.sub_eq_zero_of_le hkn,Nat.cast_zero]
      exact sub_nonpos.mpr (by exact_mod_cast hkn)
  have ht := power_tangent k (x:=x) (L:=L) (by dsimp [x]; positivity) hL
  have hm := mul_le_mul_of_nonneg_left hxl (show 0≤((k:ℝ)+1)*L^k by positivity)
  have hchoose : x^(k+1) ≤ ((k+1).factorial:ℝ)*(n.choose (k+1):ℝ) := by
    have h := (div_le_iff₀ (show (0:ℝ) < ((k+1).factorial:ℝ) by positivity)).mp
      (Nat.pow_le_choose (α := ℝ) (k+1) n)
    simpa [x,mul_comm] using h
  linarith

omit [DecidableEq α] in
theorem weight_tangent (k : ℕ) (R : Family α) {L:ℝ} (hL : 0≤L) :
    ((k:ℝ)+1)*L^k*(total R:ℝ) - (R.card:ℝ)*
      (((k:ℝ)+1)*(k:ℝ)*L^k + (k:ℝ)*L^(k+1)) ≤
      ((k+1).factorial:ℝ)*(weight (k+1) R:ℝ) := by
  classical
  let c := ((k:ℝ)+1)*L^k
  let v := ((k:ℝ)+1)*(k:ℝ)*L^k+(k:ℝ)*L^(k+1)
  have hp (A : Finset α) (_ : A∈R) :
      c*(A.card:ℝ)-v ≤ ((k+1).factorial:ℝ)*(A.card.choose (k+1):ℝ) := by
    dsimp [c,v]; linarith only [choose_tangent k A.card hL]
  have h := Finset.sum_le_sum hp
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
  simp only [Finset.sum_const,nsmul_eq_mul] at h
  unfold total weight
  push_cast
  exact h

theorem finite_weight [Fintype α] {F : Family α} (hF : UnionClosed F)
    (hSep : Separating F) (hm : 0<F.card) (k : ℕ) :
    let m : ℝ := F.card
    let d : ℝ := logTwo m
    let L : ℝ := d/2
    let n : ℕ := Fintype.card α
    ((k+1).factorial:ℝ)*(n.choose (k+2):ℝ) + m*L^(k+1)
      - ((k:ℝ)+1)*L^k*((k:ℝ)*m + ((n-1:ℕ):ℝ)*(d + 1/Real.log 2)) ≤
      ((k+1).factorial:ℝ)*(weight (k+1) F:ℝ) := by
  classical
  intro m d L n
  obtain ⟨T,hT,hN,hW⟩ := staircase hF hSep (l:=k+1) (by omega)
  let R := F \ T
  have hR : R⊆F := Finset.sdiff_subset
  have split : R.card + T.card = F.card := by
    change (F \ T).card + T.card = F.card
    rw [Finset.card_sdiff_of_subset hT,Nat.sub_add_cancel (Finset.card_le_card hT)]
  have hr : (F.card:ℝ)-(R.card:ℝ) = ((n-1:ℕ):ℝ) := by
    change (F.card:ℝ)-(R.card:ℝ) = ((Fintype.card α-1:ℕ):ℝ)
    rw [←hN]
    have h : (R.card:ℝ)+(T.card:ℝ)=(F.card:ℝ) := by exact_mod_cast split
    linarith
  have hL : 0≤L := by
    dsimp [L,d,m,logTwo]
    have hp : (1:ℝ)≤(F.card:ℝ) := by exact_mod_cast hm
    exact div_nonneg (div_nonneg (Real.log_nonneg hp) (Real.log_nonneg (by norm_num))) (by norm_num)
  have ht := trim_affine hF hR hm
  rw [hr] at ht
  change m*L - ((n-1:ℕ):ℝ)*(d+1/Real.log 2) ≤ (total R:ℝ) at ht
  have c0 : 0 ≤ ((k:ℝ)+1)*L^k := by positivity
  have tk := mul_le_mul_of_nonneg_left ht c0
  have r0 : (R.card:ℝ)≤m := by dsimp [m]; exact_mod_cast Finset.card_le_card hR
  have tsub := mul_le_mul_of_nonneg_right r0
    (show 0≤((k:ℝ)+1)*(k:ℝ)*L^k+(k:ℝ)*L^(k+1) by positivity)
  have qt := weight_tangent k R hL
  have ssum : weight (k+1) R + weight (k+1) T = weight (k+1) F := by
    exact Finset.sum_sdiff hT
  have ssum' : (weight (k+1) R:ℝ)+(weight (k+1) T:ℝ)=(weight (k+1) F:ℝ) := by exact_mod_cast ssum
  have hw : (n.choose (k+2):ℝ) ≤ (weight (k+1) T:ℝ) := by exact_mod_cast hW
  have hs := mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ ((k+1).factorial:ℝ) by positivity)
  have he := congrArg (fun z:ℝ => ((k+1).factorial:ℝ)*z) ssum'
  simp only [pow_succ] at qt tsub ⊢
  nlinarith only [tk,tsub,qt,hs,he]

end FalgasRavry
