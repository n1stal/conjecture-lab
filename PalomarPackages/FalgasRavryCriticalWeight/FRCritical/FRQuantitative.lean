module

public import FRCritical.FRWeight

@[expose] public section

namespace FalgasRavry
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

omit [DecidableEq α] in
lemma ground_log_le (F : Family α) (hm : 0<F.card) :
    logTwo F.card ≤ (Fintype.card α:ℝ) := by
  have h : F.card ≤ 2^(Fintype.card α) := by
    rw [← Fintype.card_finset]; exact Finset.card_le_univ _
  have u : (F.card:ℝ) ≤ (2:ℝ)^(Fintype.card α) := by exact_mod_cast h
  have hpos : 0<(F.card:ℝ) := by exact_mod_cast hm
  have hh := Real.log_le_log hpos u
  rw [Real.log_pow] at hh
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr hh

private lemma cross_error (k:ℕ) {d m n : ℝ} (hd : 2≤d) (hn : d≤n)
    (hm : d^3≤m) :
    d^2*(d/2)^k*n ≤ 2*(m*(d/2)^(k+1)) + n^(k+2) := by
  have hd0 : 0<d := by linarith
  have hn0 : 0≤n := by linarith
  have hm0 : 0≤m := (pow_nonneg hd0.le _).trans hm
  by_cases hs : n*d≤m
  · have hh := mul_le_mul_of_nonneg_right hs
       (show 0≤d*(d/2)^k by positivity)
    have haux : d^2*(d/2)^k*n ≤ 2*(m*(d/2)^(k+1)) := by
      rw [pow_succ (d/2) k]; nlinarith only [hh]
    exact le_add_of_le_of_nonneg haux (pow_nonneg hn0 _)
  · have dn : d^2 ≤ n := by
      apply (le_of_mul_le_mul_right (a:=d) ?_ hd0)
      nlinarith
    have kp : (d/2)^k ≤ n^k := pow_le_pow_left₀ (by positivity) (by linarith) k
    have q := mul_le_mul_of_nonneg_right
      (mul_le_mul dn kp (by positivity) hn0) hn0
    have haux : d^2*(d/2)^k*n ≤ n^(k+2) := by
      simp only [pow_succ]; nlinarith only [q]
    exact le_add_of_nonneg_of_le (by positivity) haux

private lemma total_errors (k:ℕ) {d m n c : ℝ} (hd : 2≤d) (hn : d≤n)
    (hm : d^3≤m) (hc : c≤d) :
    let a : ℝ := (k:ℝ)+1
    let b : ℝ := a+1
    let E : ℝ := (d/2)^k
    let P : ℝ := m*(d/2)^(k+1)
    let N : ℝ := n^(k+2)
    d*b*a*E*((k:ℝ)*m+n*(d+c)) + a*b*d*n^(k+1)
      ≤ 3*a*b*(b*P+N) := by
  intro a b E P N
  have hd0 : 0≤d := by linarith
  have hn0 : 0≤n := hd0.trans hn
  have hM : 0≤m := (pow_nonneg hd0 3).trans hm
  have hA : 0≤a := by dsimp [a]; positivity
  have hB : 0≤b := by dsimp [b]; positivity
  have hE : 0≤E := by dsimp [E]; positivity
  have hP : 0≤P := by dsimp [P]; positivity
  have cross : d^2*E*n ≤ 2*P+N := cross_error k hd hn hm
  have hi : d*b*a*E*((k:ℝ)*m+n*(d+c)) ≤ a*b*(2*(k:ℝ)*P + 2*(d^2*E*n)) := by
    have hsmall : n*(d+c) ≤ n*(2*d) :=
      mul_le_mul_of_nonneg_left (by linarith) hn0
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_right hsmall ((k:ℝ)*m))
      (show 0≤d*b*a*E by positivity)) ?_
    dsimp [P,E]
    rw [pow_succ]
    ring_nf
    exact le_rfl
  have hi' : a*b*(2*(k:ℝ)*P + 2*(d^2*E*n)) ≤ a*b*(2*(k:ℝ)*P+2*(2*P+N)) :=
    mul_le_mul_of_nonneg_left (by linarith only [cross]) (mul_nonneg hA hB)
  have hj : a*b*d*n^(k+1) ≤ a*b*N := by
    have q := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hn (pow_nonneg hn0 (k+1))) (mul_nonneg hA hB)
    dsimp [N]
    rw [pow_succ n (k+1)]
    nlinarith only [q]
  have hk : (2*(k:ℝ)+4)*P ≤ 3*b*P := by
    apply mul_le_mul_of_nonneg_right _ hP
    dsimp [a,b]; linarith
  have q := mul_le_mul_of_nonneg_left hk (mul_nonneg hA hB)
  linarith only [add_le_add (hi.trans hi') hj,q]

theorem quantitative_bound {F : Family α} (hF : UnionClosed F)
    (hSep : Separating F) (hm : 0<F.card) (k:ℕ)
    (hd : 2≤logTwo F.card) (hmd : (logTwo F.card)^3 ≤ (F.card:ℝ)) :
    let m : ℝ := F.card
    let d := logTwo m
    let n : ℝ := Fintype.card α
    let a : ℝ := (k:ℝ)+1
    let b : ℝ := a+1
    (d-3*a*b)*(b*(m*(d/2)^(k+1)) + n^(k+2)) ≤
      d*b*((k+1).factorial:ℝ)*(weight (k+1) F:ℝ) := by
  intro m d n a b
  have hd0 : 0≤d := by dsimp [d,m]; linarith
  have hn : d≤n := ground_log_le F hm
  have hn0 : 0≤n := hd0.trans hn
  have ha0 : 0≤a := by dsimp [a]; positivity
  have hb0 : 0<b := by dsimp [b]; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlower := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
  have hc : 1/Real.log 2 ≤ d := by
    apply le_trans ((div_le_iff₀ hlog).mpr (show 1≤2*Real.log 2 by norm_num at hlower; linarith)) hd
  let f : ℝ := (k+1).factorial
  let C : ℝ := (Fintype.card α).choose (k+2)
  have hst := choose_tangent (k+1) (Fintype.card α) (L:=n) hn0
  have hfact : ((k+2).factorial:ℝ) = b*f := by
    rw [Nat.factorial_succ (k+1),Nat.cast_mul]
    dsimp [a,b,f]; push_cast; ring
  change _ ≤ ((k+2).factorial:ℝ)*C at hst
  rw [hfact] at hst
  have stair : n^(k+2)-a*b*n^(k+1) ≤ b*f*C := by
    dsimp [a,b,n] at hst ⊢
    push_cast at hst
    simp only [pow_succ] at hst ⊢
    nlinarith only [hst]
  have S := finite_weight hF hSep hm k
  change f*C + m*(d/2)^(k+1) - a*(d/2)^k*((k:ℝ)*m + (((Fintype.card α)-1:ℕ):ℝ)*(d+1/Real.log 2))
      ≤ f*(weight (k+1) F:ℝ) at S
  have nle : (((Fintype.card α)-1:ℕ):ℝ) ≤ n := by
    dsimp [n]; exact_mod_cast Nat.sub_le (Fintype.card α) 1
  have hCorr := mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_right nle (show 0≤d+1/Real.log 2 by positivity)) ((k:ℝ)*m))
    (show 0≤a*(d/2)^k by positivity)
  have S' : f*C + m*(d/2)^(k+1) - a*(d/2)^k*((k:ℝ)*m+n*(d+1/Real.log 2))
    ≤ f*(weight (k+1) F:ℝ) := by linarith only [S,hCorr]
  have U := mul_le_mul_of_nonneg_left S' (show 0≤d*b by positivity)
  have D := mul_le_mul_of_nonneg_left stair hd0
  have E := total_errors k hd hn hmd hc
  change d*b*a*(d/2)^k*((k:ℝ)*m+n*(d+1/Real.log 2)) + a*b*d*n^(k+1) ≤
    3*a*b*(b*(m*(d/2)^(k+1))+n^(k+2)) at E
  linarith only [U,D,E]
end FalgasRavry
