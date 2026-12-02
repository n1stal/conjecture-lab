module
public import ProbUnion
public import LiftModel
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Slice
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace JiangPolyanskii
open scoped BigOperators
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

lemma cut_exp_one : Real.exp 1 ≤ 3 := by
  have h := Real.abs_exp_sub_one_le (x := 1) (by norm_num)
  have h' := (abs_le.mp h).2
  norm_num at h'
  linarith

theorem cut_choose_bound (s N : ℕ) (hs : 0 < s) (hN : 0 < N)
    (hle : s ≤ 2002*N) :
    (Nat.choose (2002*N) s : ℝ) ≤ (6006*(N:ℝ)/s)^s := by
  let n := 2002*N
  let x : ℝ := s / (n:ℝ)
  have hn : 0 < (n:ℝ) := by dsimp [n]; positivity
  have hsR : 0 < (s:ℝ) := by exact_mod_cast hs
  have hx : 0 < x := div_pos hsR hn
  have hle' : s ≤ n := hle
  have hterm : (n.choose s : ℝ) * x^s ≤ (x+1)^n := by
    rw [add_pow]
    have hh := Finset.single_le_sum (f:=fun i : ℕ => x^i * (1:ℝ)^(n-i) * n.choose i)
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hle'))
    simpa [mul_comm] using hh
  have hnx : (n:ℝ)*x = s := by dsimp [x]; field_simp
  have hex : (x+1)^n ≤ (3:ℝ)^s := calc
    _ ≤ (Real.exp x)^n := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) _
    _ = Real.exp (s:ℝ) := by rw [← Real.exp_nat_mul, hnx]
    _ = (Real.exp 1)^s := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (3:ℝ)^s := pow_le_pow_left₀ (Real.exp_nonneg _) cut_exp_one _
  have h := le_trans hterm hex
  have h' := (le_div_iff₀ (pow_pos hx _)).mpr h
  rw [← div_pow] at h'
  convert h' using 1
  dsimp [x,n]
  push_cast
  field_simp
  ring

theorem cut_small_bound (s N : ℕ) (hs : 0 < s) (hN : 0 < N)
    (hsmall : 1000*s ≤ N) :
    (Nat.choose (2002*N) s : ℝ) * (2:ℝ)^(2002*s) *
      ((s:ℝ)/N)^(900*s) ≤ (1/16:ℝ)^s := by
  let x : ℝ := s / (N:ℝ)
  have hx : 0 < x := by dsimp [x]; positivity
  have hxle : x ≤ 1/1000 := by
    dsimp [x]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<N)).mpr
    have hh : (1000:ℝ)*s≤N := by exact_mod_cast hsmall
    linarith
  have hbase : 6006*(N:ℝ)/s = 6006/x := by
    dsimp [x]; field_simp
  have hchoose := cut_choose_bound s N hs hN (by omega)
  calc
    _ ≤ (6006*(N:ℝ)/s)^s * (2:ℝ)^(2002*s) * x^(900*s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hchoose (by positivity)) (by positivity)
    _ = (6006*(2:ℝ)^2002 * x^899)^s := by
      rw [hbase,pow_mul,pow_mul,← mul_pow,← mul_pow]
      congr 1
      calc
        6006 / x * (2:ℝ)^2002 * x^900 = 6006 * (2:ℝ)^2002 * (x^899*x) / x := by rw [←pow_succ]; ring
        _ = _ := by field_simp
    _ ≤ (6006*(2:ℝ)^2002 * (1/1000:ℝ)^899)^s := by
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxle _) (by positivity)
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      norm_num

theorem cut_large_bound (s N : ℕ) (hs : 0 < s) (hN : 0 < N)
    (hle : s ≤ 2002*N) (hlarge : N ≤ 1000*s) :
    (Nat.choose (2002*N) s : ℝ) * (1/2:ℝ)^(65*s) ≤ (1/16:ℝ)^s := by
  have hNR : (N:ℝ)≤1000*s := by exact_mod_cast hlarge
  have hbase : 6006*(N:ℝ)/s ≤ 6006000 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<s)).mpr
    linarith
  calc
    _ ≤ (6006*(N:ℝ)/s)^s * (1/2:ℝ)^(65*s) :=
      mul_le_mul_of_nonneg_right (cut_choose_bound s N hs hN hle) (by positivity)
    _ ≤ (6006000:ℝ)^s * (1/2:ℝ)^(65*s) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase _) (by positivity)
    _ = ((6006000:ℝ) * (1/2:ℝ)^65)^s := by rw [pow_mul,←mul_pow]
    _ ≤ _ := by apply pow_le_pow_left₀ (by positivity); norm_num

theorem cut_union_bound {Ω : Type*} [Fintype Ω] (N : ℕ) (hN : 0<N)
    (bad : Finset (BlockV N) → Ω → Prop)
    (hsmall : ∀ S, 0<S.card → 2*S.card≤2002*N → 1000*S.card≤N →
      uniformProb Ω (bad S) ≤ (2:ℝ)^(2002*S.card)*((S.card:ℝ)/N)^(900*S.card))
    (hlarge : ∀ S, 0<S.card → 2*S.card≤2002*N → N≤1000*S.card →
      uniformProb Ω (bad S) ≤ (1/2:ℝ)^(65*S.card)) :
    uniformProb Ω (fun x => ∃ S, 0<S.card ∧ 2*S.card≤2002*N ∧ bad S x) ≤ 1/8 := by
  classical
  let n := 2002*N
  let R : Fin (n+1) → Ω → Prop := fun s x =>
    ∃ S : (powersetCard s.val (univ : Finset (BlockV N))), 0<s.val ∧ 2*s.val≤n ∧ bad S.val x
  have hEvent : (fun x => ∃ S, 0<S.card ∧ 2*S.card≤2002*N ∧ bad S x) =
      (fun x => ∃ s, R s x) := by
    funext x
    apply propext
    constructor
    · rintro ⟨S,hs,hle,hbad⟩
      let s : Fin (n+1) := ⟨S.card, by dsimp [n]; omega⟩
      refine ⟨s, ⟨S, ?_⟩, hs, hle, hbad⟩
      simp [s,mem_powersetCard]
    · rintro ⟨s, S,hs,hle,hbad⟩
      have hc := (mem_powersetCard.mp S.property).2
      exact ⟨S.val, by omega, by dsimp [n] at hle; omega, hbad⟩
  rw [hEvent]
  apply le_trans (uniformProb_union R)
  have hper : ∀ s : Fin (n+1), uniformProb Ω (R s) ≤
      if s.val=0 then 0 else (1/16:ℝ)^s.val := by
    intro s
    by_cases hs : s.val=0
    · have he : R s = fun _ => False := by
        funext x
        apply propext
        constructor
        · rintro ⟨_,hp,_,_⟩
          omega
        · intro h; exact h.elim
      rw [he]
      simp [hs,uniformProb]
    by_cases hle : 2*s.val≤n
    · simp only [ite_eq_right hs]
      have hspos : 0<s.val := Nat.pos_of_ne_zero hs
      have hcard : Fintype.card ↑(powersetCard s.val (univ : Finset (BlockV N))) = n.choose s.val := by
        rw [Fintype.card_coe, card_powersetCard, card_univ]
        simp only [BlockV,n,Fintype.card_prod,Fintype.card_fin]
      by_cases hsm : 1000*s.val≤N
      · calc
          _ ≤ ∑ S : ↑(powersetCard s.val (univ : Finset (BlockV N))), uniformProb Ω (bad S.val) := by
            apply le_trans (uniformProb_mono _ _ ?_) (uniformProb_union (fun S : ↑(powersetCard s.val (univ : Finset (BlockV N))) => bad S.val))
            rintro x ⟨S,_,_,hb⟩
            exact ⟨S,hb⟩
          _ ≤ ∑ _S : ↑(powersetCard s.val (univ : Finset (BlockV N))), (2:ℝ)^(2002*s.val)*((s.val:ℝ)/N)^(900*s.val) := by
            apply Finset.sum_le_sum
            intro S _
            have hc := (mem_powersetCard.mp S.property).2
            have hp := hsmall S.val (by omega) (by dsimp [n] at hle; omega) (by omega)
            simpa only [hc] using hp
          _ ≤ _ := by
            simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard]
            rw [←mul_assoc]
            exact cut_small_bound _ _ hspos hN hsm
      · have hlg : N≤1000*s.val := by omega
        calc
          _ ≤ ∑ S : ↑(powersetCard s.val (univ : Finset (BlockV N))), uniformProb Ω (bad S.val) := by
            apply le_trans (uniformProb_mono _ _ ?_) (uniformProb_union (fun S : ↑(powersetCard s.val (univ : Finset (BlockV N))) => bad S.val))
            rintro x ⟨S,_,_,hb⟩
            exact ⟨S,hb⟩
          _ ≤ ∑ _S : ↑(powersetCard s.val (univ : Finset (BlockV N))), (1/2:ℝ)^(65*s.val) := by
            apply Finset.sum_le_sum
            intro S _
            have hc := (mem_powersetCard.mp S.property).2
            have hp := hlarge S.val (by omega) (by dsimp [n] at hle; omega) (by omega)
            simpa only [hc] using hp
          _ ≤ _ := by
            simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard]
            exact cut_large_bound _ _ hspos hN (by dsimp [n] at hle; omega) hlg
    · have he : R s = fun _ => False := by
        funext x
        apply propext
        constructor
        · rintro ⟨_,_,hp,_⟩
          exact hle hp
        · intro h; exact h.elim
      have hzero : uniformProb Ω (R s)=0 := by simp [he,uniformProb]
      rw [hzero]
      simp only [ite_eq_right hs]
      positivity
  refine le_trans (Finset.sum_le_sum (fun s _ => hper s)) ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, ite_true, zero_add, Fin.val_succ, Nat.succ_ne_zero, ite_false, pow_succ]
  rw [←Finset.sum_mul]
  have hg : (∑ i : Fin n, (1/16:ℝ)^i.val) * (1-1/16) = 1-(1/16:ℝ)^n := by
    rw [Fin.sum_univ_eq_sum_range]
    exact geom_sum_mul_of_le_one (by norm_num) n
  have hnon : 0≤(1/16:ℝ)^n := by positivity
  linarith

#print axioms cut_union_bound
end
end JiangPolyanskii
