module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

open scoped BigOperators
open Finset
namespace Douai

/-! Coefficient computation for the rational generating-function bridge.
The finite incidence assumptions are explicit, not proofs of geometric realization. -/

abbrev Q := ℚ

theorem weighted_incidence_reindex
    {T R I : Type*} [Fintype T] [Fintype R] [DecidableEq R]
    (slots : T → Finset I) (rid : T → I → R)
    (wT : T → Q) (wR : R → Q) (b : I → Q)
    (c : T → I → Q) (g : R → Q)
    (hweight : ∀ t i, i ∈ slots t → wT t * b i = wR (rid t i))
    (hfiber : ∀ r, (∑ t, ∑ i ∈ (slots t).filter (fun i => rid t i = r), c t i)
                    = g r) :
    (∑ t, wT t * ∑ i ∈ slots t, c t i * b i) =
      ∑ r, wR r * (g r) := by
  classical
  calc
    (∑ t, wT t * ∑ i ∈ slots t, c t i * b i)
        = ∑ t, ∑ i ∈ slots t, wR (rid t i) * c t i := by
          apply sum_congr rfl
          intro t _
          rw [mul_sum]
          apply sum_congr rfl
          intro i hi
          rw [← hweight t i hi]
          ring
    _ = ∑ t, ∑ i ∈ slots t, ∑ r : R,
          if rid t i = r then wR r * c t i else 0 := by
          apply sum_congr rfl
          intro t _
          apply sum_congr rfl
          intro i _
          simp
    _ = ∑ r : R, ∑ t, ∑ i ∈ slots t,
          if rid t i = r then wR r * c t i else 0 := by
          rw [sum_comm]
          apply sum_congr rfl
          intro t _
          rw [sum_comm]
    _ = ∑ r : R, wR r * (∑ t, ∑ i ∈ (slots t).filter (fun i => rid t i = r), c t i) := by
          apply sum_congr rfl
          intro r _
          rw [mul_sum]
          apply sum_congr rfl
          intro t _
          rw [mul_sum, sum_filter]
    _ = ∑ r, wR r * (g r) := by
          simp_rw [hfiber]

theorem weighted_wall_correction
    {T R I : Type*} [Fintype T] [Fintype R] [DecidableEq R]
    (slots : T → Finset I) (rid : T → I → R)
    (wT : T → Q) (wR : R → Q) (b : I → Q)
    (c : T → I → Q) (m : R → Q)
    (hweight : ∀ t i, i ∈ slots t → wT t * b i = wR (rid t i))
    (hfiber : ∀ r, (∑ t, ∑ i ∈ (slots t).filter (fun i => rid t i = r), c t i)
                    = 3 * m r - 12) :
    (∑ t, wT t * ∑ i ∈ slots t, c t i * b i) =
      ∑ r, wR r * (3 * m r - 12) := by
  classical
  calc
    (∑ t, wT t * ∑ i ∈ slots t, c t i * b i)
        = ∑ t, ∑ i ∈ slots t, wR (rid t i) * c t i := by
          apply sum_congr rfl
          intro t _
          rw [mul_sum]
          apply sum_congr rfl
          intro i hi
          rw [← hweight t i hi]
          ring
    _ = ∑ t, ∑ i ∈ slots t, ∑ r : R,
          if rid t i = r then wR r * c t i else 0 := by
          apply sum_congr rfl
          intro t _
          apply sum_congr rfl
          intro i _
          simp
    _ = ∑ r : R, ∑ t, ∑ i ∈ slots t,
          if rid t i = r then wR r * c t i else 0 := by
          rw [sum_comm]
          apply sum_congr rfl
          intro t _
          rw [sum_comm]
    _ = ∑ r : R, wR r * (∑ t, ∑ i ∈ (slots t).filter (fun i => rid t i = r), c t i) := by
          apply sum_congr rfl
          intro r _
          rw [mul_sum]
          apply sum_congr rfl
          intro t _
          rw [mul_sum, sum_filter]
    _ = ∑ r, wR r * (3 * m r - 12) := by
          simp_rw [hfiber]

theorem weighted_fan_cancel {T R I : Type*} [Fintype T] [Fintype R] [DecidableEq R]
    (slots : T → Finset I) (rid : T → I → R)
    (wT : T → Q) (wR : R → Q) (b : I → Q)
    (c : T → I → Q) (m : R → Q)
    (B : T → Q)
    (hweight : ∀ t i, i ∈ slots t → wT t * b i = wR (rid t i))
    (hfiber : ∀ r, (∑ t, ∑ i ∈ (slots t).filter (fun i => rid t i = r), c t i)
                    = 3 * m r - 12) :
    (1/12 : Q) * (∑ t, B t * wT t) + ∑ r, (1 - m r / 4) * wR r =
      (1/12 : Q) * ∑ t, (B t - ∑ i ∈ slots t, c t i * b i) * wT t := by
  classical
  have h := weighted_wall_correction slots rid wT wR b c m hweight hfiber
  have h' : (∑ t, (∑ i ∈ slots t, c t i * b i) * wT t) =
      ∑ r, wR r * (3 * m r - 12) := by
    simpa only [mul_comm (∑ i ∈ slots _, c _ i * b i)] using h
  rw [show (∑ t, (B t - ∑ i ∈ slots t, c t i * b i) * wT t) =
        (∑ t, B t * wT t) - ∑ t, (∑ i ∈ slots t, c t i * b i) * wT t by simp_rw [sub_mul, sum_sub_distrib]]
  rw [h']
  have hr : (∑ r, (1 - m r / 4) * wR r) =
      -(1/12 : Q) * ∑ r, wR r * (3 * m r - 12) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    ring
  rw [hr]
  ring

open Polynomial

private theorem pow_coeff_zero (b : ℕ) :
    (((1 : Q[X]) - X)^b).coeff 0 = 1 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub, coeff_mul_X_zero, ih, sub_zero]

private theorem pow_coeff_one (b : ℕ) :
    (((1 : Q[X]) - X)^b).coeff 1 = -(b : Q) := by
  induction b with
  | zero => simp only [pow_zero, Polynomial.coeff_one, Nat.cast_zero, neg_zero, one_ne_zero, ite_false]
  | succ b ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub, show (1:ℕ)=0+1 by rfl, coeff_mul_X, ih, pow_coeff_zero]
    push_cast
    ring

private theorem pow_coeff_two (b : ℕ) :
    (((1 : Q[X]) - X)^b).coeff 2 = (b : Q) * ((b : Q)-1) / 2 := by
  induction b with
  | zero => norm_num [Polynomial.coeff_one]
  | succ b ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub, show (2:ℕ)=1+1 by rfl, coeff_mul_X, ih, pow_coeff_one]
    push_cast
    ring

private theorem pow_coeff_three (b : ℕ) :
    (((1 : Q[X]) - X)^b).coeff 3 =
      -(b : Q) * ((b : Q)-1) * ((b : Q)-2) / 6 := by
  induction b with
  | zero => norm_num [Polynomial.coeff_one]
  | succ b ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub, show (3:ℕ)=2+1 by rfl, coeff_mul_X, ih, pow_coeff_two]
    push_cast
    ring

/-- Quadratic jet of the normalized geometric-series factor. This proves the
    actual polynomial congruence N=(1-X)^b and D=1-N, after clearing the
    vanishing denominator X. -/
noncomputable def normalizedJet (b : ℕ) : Q[X] :=
    C ((b : Q)⁻¹) + 
      C (-((b : Q)+1) / (2*(b : Q))) * X +
      C (((b : Q)^2-1)/(12*(b : Q))) * X^2

theorem normalized_factor_jet (b : ℕ) (hb : b ≠ 0) :
    ∀ k < 4, ((1-((1 : Q[X])-X)^b) * normalizedJet b -
        X * ((1 : Q[X])-X)^b).coeff k = 0 := by
  intro k hk
  have hbq : (b : Q) ≠ 0 := by exact_mod_cast hb
  have hd0 : (1-((1 : Q[X])-X)^b).coeff 0 = 0 := by
    rw [coeff_sub, Polynomial.coeff_one, pow_coeff_zero]
    norm_num
  have hd1 : (1-((1 : Q[X])-X)^b).coeff 1 = (b : Q) := by
    rw [coeff_sub, Polynomial.coeff_one, pow_coeff_one]
    norm_num
  have hd2 : (1-((1 : Q[X])-X)^b).coeff 2 = -(b : Q)*((b : Q)-1)/2 := by
    rw [coeff_sub, Polynomial.coeff_one, pow_coeff_two]
    norm_num
    ring
  have hd3 : (1-((1 : Q[X])-X)^b).coeff 3 =
      (b : Q)*((b : Q)-1)*((b : Q)-2)/6 := by
    rw [coeff_sub, Polynomial.coeff_one, pow_coeff_three]
    norm_num
    ring
  have hj0 : (normalizedJet b).coeff 0 = (b : Q)⁻¹ := by
    simp [normalizedJet, coeff_X_pow]
  have hj1 : (normalizedJet b).coeff 1 = -((b : Q)+1)/(2*(b : Q)) := by
    simp [normalizedJet, coeff_X_pow]
  have hj2 : (normalizedJet b).coeff 2 = (((b : Q)^2-1)/(12*(b : Q))) := by
    simp [normalizedJet, coeff_X_pow]
  have h1 : Finset.antidiagonal 1 = {(0,1),(1,0)} := by decide
  have h2 : Finset.antidiagonal 2 = {(0,2),(1,1),(2,0)} := by decide
  have h3 : Finset.antidiagonal 3 = {(0,3),(1,2),(2,1),(3,0)} := by decide
  rcases k with _ | _ | _ | _ | k
  · rw [coeff_sub, coeff_mul, coeff_X_mul_zero, Nat.antidiagonal_zero, sum_singleton]
    change (1-((1 : Q[X])-X)^b).coeff 0 * (normalizedJet b).coeff 0 - 0 = 0
    rw [hd0]
    ring
  · rw [coeff_sub, coeff_mul, coeff_X_mul, h1,
      sum_insert (by decide : (0,1) ∉ ({(1,0)} : Finset (ℕ × ℕ))), sum_singleton]
    rw [hd0, hd1, hj0, pow_coeff_zero]
    field_simp
    ring
  · rw [coeff_sub, coeff_mul, coeff_X_mul, h2,
      sum_insert (by decide : (0,2) ∉ ({(1,1),(2,0)} : Finset (ℕ × ℕ))),
      sum_insert (by decide : (1,1) ∉ ({(2,0)} : Finset (ℕ × ℕ))), sum_singleton]
    rw [hd0, hd1, hd2, hj0, hj1, pow_coeff_one]
    field_simp
    ring
  · rw [coeff_sub, coeff_mul, coeff_X_mul, h3,
      sum_insert (by decide : (0,3) ∉ ({(1,2),(2,1),(3,0)} : Finset (ℕ × ℕ))),
      sum_insert (by decide : (1,2) ∉ ({(2,1),(3,0)} : Finset (ℕ × ℕ))),
      sum_insert (by decide : (2,1) ∉ ({(3,0)} : Finset (ℕ × ℕ))), sum_singleton]
    rw [hd0, hd1, hd2, hd3, hj0, hj1, hj2, pow_coeff_two]
    field_simp
    ring
  · omega

/-- Conversion of the constant, linear and quadratic coefficients at t=1
to the centered second moment. -/
theorem centered_moment {I : Type*} [Fintype I]
    (h : I → Q) (k : I → Q) (n V G : Q)
    (hV : ∑ i, h i = V)
    (h1 : ∑ i, h i * k i = n*V/2)
    (h2 : ∑ i, h i * (k i*(k i-1)/2) = (3*n^2-5*n)*V/24+G/12) :
    ∑ i, h i * (k i-n/2)^2 = n*V/12+G/6 := by
  classical
  have hx : (∑ i, h i * (k i-n/2)^2) =
      2 * (∑ i, h i * (k i*(k i-1)/2)) +
      (1-n) * (∑ i, h i*k i) + n^2/4 * (∑ i, h i) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  rw [hx, hV, h1, h2]
  ring

private theorem mul_coeff_zero (p q : Q[X]) :
    (p*q).coeff 0 = p.coeff 0*q.coeff 0 := by
  rw [coeff_mul, Nat.antidiagonal_zero, sum_singleton]

private theorem mul_coeff_one (p q : Q[X]) :
    (p*q).coeff 1 = p.coeff 0*q.coeff 1+p.coeff 1*q.coeff 0 := by
  rw [coeff_mul, show Finset.antidiagonal 1 = {(0,1),(1,0)} by decide,
      sum_insert (by decide : (0,1) ∉ ({(1,0)} : Finset (ℕ×ℕ))), sum_singleton]

private theorem mul_coeff_two (p q : Q[X]) :
    (p*q).coeff 2 = p.coeff 0*q.coeff 2+p.coeff 1*q.coeff 1+p.coeff 2*q.coeff 0 := by
  rw [coeff_mul, show Finset.antidiagonal 2 = {(0,2),(1,1),(2,0)} by decide,
      sum_insert (by decide : (0,2) ∉ ({(1,1),(2,0)} : Finset (ℕ×ℕ))),
      sum_insert (by decide : (1,1) ∉ ({(2,0)} : Finset (ℕ×ℕ))), sum_singleton]
  ring

/-- Generic finite product of weighted normalized quadratic jets. -/
theorem finite_product_jet {I : Type*} [DecidableEq I]
    (s : Finset I) (p : I → Q[X]) (w a d : I → Q)
    (h0 : ∀ i, (p i).coeff 0 = w i)
    (h1 : ∀ i, (p i).coeff 1 = w i * a i)
    (h2 : ∀ i, (p i).coeff 2 = w i * d i) :
    let W := ∏ i ∈ s, w i
    let A := ∑ i ∈ s, a i
    let D := ∑ i ∈ s, d i
    let A2 := ∑ i ∈ s, (a i)^2
    (∏ i ∈ s, p i).coeff 0 = W ∧
    (∏ i ∈ s, p i).coeff 1 = W*A ∧
    (∏ i ∈ s, p i).coeff 2 = W*(D+(A^2-A2)/2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Polynomial.coeff_one]
  | insert i s hi ih =>
    dsimp at ih ⊢
    rcases ih with ⟨ih0,ih1,ih2⟩
    simp only [prod_insert hi, sum_insert hi]
    rw [mul_coeff_zero, mul_coeff_one, mul_coeff_two, h0, h1, h2, ih0, ih1, ih2]
    constructor
    · rfl
    constructor <;> ring

/-- The top-, wall-, and ridge-stratum quadratic jet coefficients after expansion. -/
theorem fan_coeffs_from_incidence
    {S T R : Type*} [Fintype S] [Fintype T] [Fintype R]
    (n : Q) (wS : S → Q) (wT : T → Q) (wR : R → Q)
    (AS BS : S → Q) (AT B : T → Q) (m : R → Q)
    (hlinear : ∑ s, wS s * AS s = 2 * ∑ t, wT t)
    (hdiagonal : ∑ s, wS s * BS s = ∑ t, wT t * B t)
    (hpair : ∑ s, wS s * ((AS s)^2-BS s) = 2 * ∑ r, wR r * m r)
    (hwall : ∑ t, wT t * AT t = ∑ r, wR r * m r) :
    ((∑ s, wS s * (-(AS s+n)/2)) + ∑ t, wT t =
      -n/2 * ∑ s, wS s) ∧
    ((∑ s, wS s * ((BS s-n)/12+((AS s+n)^2-(BS s+2*AS s+n))/8)) -
      (∑ t, wT t * (AT t+n-1)/2) + ∑ r, wR r =
      (3*n^2-5*n)/24 * (∑ s, wS s) +
      1/12 * (∑ t, B t * wT t) + ∑ r, (1-m r/4) * wR r) := by
  classical
  have hlin : (∑ s, wS s * (-(AS s+n)/2)) =
      -1/2*(∑ s, wS s*AS s) - n/2*(∑ s,wS s) := by
    rw [mul_sum, mul_sum, ←sum_sub_distrib]
    exact sum_congr rfl fun s _ => by ring
  constructor
  · rw [hlin,hlinear]
    ring
  · have ht : (∑ s, wS s * ((BS s-n)/12+((AS s+n)^2-(BS s+2*AS s+n))/8)) =
        1/12*(∑ s,wS s*BS s) + 1/8*(∑ s,wS s*((AS s)^2-BS s)) +
        (n-1)/4*(∑ s,wS s*AS s) + (3*n^2-5*n)/24*(∑ s,wS s) := by
      rw [mul_sum,mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
      exact sum_congr rfl fun s _ => by ring
    have hw : (∑ t,wT t*(AT t+n-1)/2) =
        1/2*(∑ t,wT t*AT t)+(n-1)/2*(∑ t,wT t) := by
      rw [mul_sum,mul_sum,←sum_add_distrib]
      exact sum_congr rfl fun t _ => by ring
    have hr : (∑ r,(1-m r/4)*wR r) =
        (∑ r,wR r)-1/4*(∑ r,wR r*m r) := by
      rw [mul_sum,←sum_sub_distrib]
      exact sum_congr rfl fun r _ => by ring
    have hcomm : (∑ t, B t*wT t) = ∑ t,wT t*B t := sum_congr rfl fun t _ => mul_comm _ _
    rw [ht,hw,hr,hcomm,hlinear,hdiagonal,hpair,hwall]
    ring

noncomputable def coneJet {I : Type*} (s : Finset I) (b : I → ℕ) : Q[X] :=
    ∏ i ∈ s, normalizedJet (b i)

noncomputable def coneWeight {I : Type*} (s : Finset I) (b : I → ℕ) : Q :=
    ∏ i ∈ s, ((b i : ℕ) : Q)⁻¹

theorem cone_jet_coeffs {I : Type*} [DecidableEq I] (s : Finset I) (b : I → ℕ)
    (hb : ∀ i, b i ≠ 0) :
    let W := coneWeight s b
    let n : Q := s.card
    let A := ∑ i ∈ s, (b i : Q)
    let B := ∑ i ∈ s, (b i : Q)^2
    (coneJet s b).coeff 0 = W ∧
    (coneJet s b).coeff 1 = W * (-(A+n)/2) ∧
    (coneJet s b).coeff 2 = W*((B-n)/12+((A+n)^2-(B+2*A+n))/8) := by
  classical
  let w (i : I) := (b i : Q)⁻¹
  let a (i : I) := -((b i : Q)+1)/2
  let d (i : I) := ((b i : Q)^2-1)/12
  have h0 (i : I) : (normalizedJet (b i)).coeff 0 = w i := by
    simp [normalizedJet, w, coeff_X_pow]
  have h1 (i : I) : (normalizedJet (b i)).coeff 1 = w i*a i := by
    have hi : (b i : Q) ≠ 0 := by exact_mod_cast hb i
    simp [normalizedJet, w, a, coeff_X_pow]
    field_simp
  have h2 (i : I) : (normalizedJet (b i)).coeff 2 = w i*d i := by
    have hi : (b i : Q) ≠ 0 := by exact_mod_cast hb i
    simp [normalizedJet, w, d, coeff_X_pow]
    field_simp
  have hprod := finite_product_jet s (fun i => normalizedJet (b i)) w a d h0 h1 h2
  dsimp at hprod ⊢
  obtain ⟨hp0,hp1,hp2⟩ := hprod
  unfold coneJet coneWeight
  change (∏ i ∈ s, normalizedJet (b i)).coeff 0 = (∏ i ∈ s,w i) ∧ _
  rw [hp0,hp1,hp2]
  have ha : (∑ i ∈ s, a i) = -((∑ i ∈ s,(b i : Q))+(s.card : Q))/2 := by
    simp only [a, div_eq_mul_inv, ←sum_mul, sum_neg_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  have hd : (∑ i ∈ s,d i) = ((∑ i ∈ s,(b i : Q)^2)-(s.card : Q))/12 := by
    simp only [d, div_eq_mul_inv, ←sum_mul, sum_sub_distrib, sum_const,nsmul_eq_mul,mul_one]
  have ha2 : (∑ i ∈ s,(a i)^2) =
      ((∑ i ∈ s,(b i : Q)^2)+2*(∑ i ∈ s,(b i : Q))+(s.card : Q))/4 := by
    calc
      _ = ∑ i ∈ s, ((b i : Q)^2+2*(b i : Q)+1)/4 := by
        exact sum_congr rfl (fun i _ => by dsimp [a]; ring)
      _ = _ := by
        simp only [div_eq_mul_inv, ←sum_mul,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one]
  rw [ha,hd,ha2]
  constructor
  · rfl
  constructor <;> ring

/-- Weighted incidence identities derived from abstract single-ray deletion
    maps and their codimension-one fibers. Geometric fan realizability of
    these maps remains outside this module. -/
theorem fan_incidence_equalities
    {S T R I : Type*} [Fintype S] [Fintype T] [Fintype R] [DecidableEq R]
    [DecidableEq T] [DecidableEq I]
    (top : S → Finset I) (wall : T → Finset I)
    (delS : S → I → T) (delT : T → I → R)
    (wS : S → Q) (wT : T → Q) (wR : R → Q)
    (b : I → Q) (B : T → Q) (m : R → Q)
    (hSweight : ∀ s i, i ∈ top s → wS s*b i=wT (delS s i))
    (hTweight : ∀ t i, i ∈ wall t → wT t*b i=wR (delT t i))
    (hdel : ∀ s i, i ∈ top s → wall (delS s i) = (top s).erase i)
    (hSfiber : ∀ t, (∑ s, ∑ _i ∈ (top s).filter (fun i => delS s i=t), (1:Q))=2)
    (hSfiberB : ∀ t, (∑ s, ∑ i ∈ (top s).filter (fun i => delS s i=t), b i)=B t)
    (hTfiber : ∀ r, (∑ t, ∑ _i ∈ (wall t).filter (fun i => delT t i=r),(1:Q))=m r) :
    (∑ s, wS s*(∑ i ∈ top s,b i)) = 2*∑ t,wT t ∧
    (∑ s, wS s*(∑ i ∈ top s,(b i)^2)) = ∑ t,wT t*B t ∧
    (∑ s, wS s*((∑ i ∈ top s,b i)^2-∑ i ∈ top s,(b i)^2)) = 2*∑ r,wR r*m r ∧
    (∑ t, wT t*(∑ i ∈ wall t,b i)) = ∑ r,wR r*m r := by
  classical
  have hlin := weighted_incidence_reindex top delS wS wT b (fun _ _ => 1) (fun _ => 2) hSweight hSfiber
  simp only [one_mul] at hlin
  rw [show (∑ t,wT t*(2:Q)) = 2*(∑ t,wT t) by rw [←sum_mul]; ring] at hlin
  have hdiag := weighted_incidence_reindex top delS wS wT b (fun _ i => b i) B hSweight hSfiberB
  simp only [←pow_two] at hdiag
  have hwall := weighted_incidence_reindex wall delT wT wR b (fun _ _ => 1) m hTweight hTfiber
  simp only [one_mul] at hwall
  have hfiber (t : T) : 
      (∑ s, ∑ _i ∈ (top s).filter (fun i => delS s i=t), (∑ j ∈ wall t,b j)) =
      2*(∑ j ∈ wall t,b j) := by
    have h := hSfiber t
    rw [←h]
    rw [sum_mul]
    apply sum_congr rfl
    intro s _
    rw [sum_mul]
    simp
  have hfiber' (t : T) :
      (∑ s, ∑ i ∈ (top s).filter (fun i => delS s i=t), (∑ j ∈ wall (delS s i),b j)) =
       2*(∑ j ∈ wall t,b j) := by
    rw [←hfiber t]
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  have hpair := weighted_incidence_reindex top delS wS wT b
        (fun s i => ∑ j ∈ wall (delS s i),b j)
        (fun t => 2*(∑ j ∈ wall t,b j)) hSweight hfiber'
  have hpairL (s : S) :
      (∑ i ∈ top s, (∑ j ∈ wall (delS s i),b j)*b i) =
      (∑ i ∈ top s,b i)^2-∑ i ∈ top s,(b i)^2 := by
    rw [pow_two, sum_mul, ←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rw [hdel s i hi]
    have he : (∑ j ∈ (top s).erase i,b j) = (∑ j ∈ top s,b j)-b i := by
      have h := sum_erase_add (top s) (fun j => b j) hi
      linarith
    rw [he]
    ring
  simp_rw [hpairL] at hpair
  have hpairR : (∑ t,wT t*(2*(∑ j ∈ wall t,b j))) = 2*(∑ t,wT t*(∑ j ∈ wall t,b j)) := by
    rw [mul_sum]
    exact sum_congr rfl (fun t _ => by ring)
  rw [hpairR,hwall] at hpair
  exact ⟨hlin,hdiag,hpair,hwall⟩

noncomputable def fanJet {S T R I : Type*} [Fintype S] [Fintype T] [Fintype R]
    (top : S → Finset I) (wall : T → Finset I) (ridge : R → Finset I) (b : I → ℕ) : Q[X] :=
    (∑ s, coneJet (top s) b) + X*(∑ t, coneJet (wall t) b) + X^2*(∑ r, coneJet (ridge r) b)

/-- Main finite proof for the first three coefficients of a fan jet. Incidence
    assumptions refer to ray deletion maps and rank-two correction coefficients,
    not to the final ridge identity. This is not a geometric realization theorem. -/
theorem finite_fan_jet
    {S T R I : Type*} [Fintype S] [Fintype T] [Fintype R]
    [DecidableEq R] [DecidableEq T] [DecidableEq I]
    (n : ℕ) (top : S → Finset I) (wall : T → Finset I) (ridge : R → Finset I)
    (delS : S → I → T) (delT : T → I → R) (b : I → ℕ)
    (B : T → Q) (m : R → Q) (c : T → I → Q)
    (hb : ∀ i, b i ≠ 0)
    (hcardS : ∀ s, (top s).card=n)
    (hcardT : ∀ t, (wall t).card+1=n)
    (hdelS : ∀ s i, i ∈ top s → wall (delS s i)=(top s).erase i)
    (hdelT : ∀ t i, i ∈ wall t → ridge (delT t i)=(wall t).erase i)
    (hSfiber : ∀ t, (∑ s, ∑ _i ∈ (top s).filter (fun i => delS s i=t),(1:Q))=2)
    (hSfiberB : ∀ t, (∑ s, ∑ i ∈ (top s).filter (fun i => delS s i=t),(b i:Q))=B t)
    (hTfiber : ∀ r, (∑ t, ∑ _i ∈ (wall t).filter (fun i => delT t i=r),(1:Q))=m r)
    (hcfiber : ∀ r, (∑ t, ∑ i ∈ (wall t).filter (fun i => delT t i=r),c t i)=3*m r-12) :
    let V := ∑ s, coneWeight (top s) b
    let G := ∑ t, (B t-∑ i ∈ wall t,c t i*(b i:Q))*coneWeight (wall t) b
    let H := fanJet top wall ridge b
    H.coeff 0 = V ∧ H.coeff 1 = -(n:Q)*V/2 ∧
      H.coeff 2 = (3*(n:Q)^2-5*(n:Q))*V/24+G/12 := by
  classical
  let wS : S → Q := fun s => coneWeight (top s) b
  let wT : T → Q := fun t => coneWeight (wall t) b
  let wR : R → Q := fun r => coneWeight (ridge r) b
  let AS : S → Q := fun s => ∑ i ∈ top s,(b i:Q)
  let BS : S → Q := fun s => ∑ i ∈ top s,(b i:Q)^2
  let AT : T → Q := fun t => ∑ i ∈ wall t,(b i:Q)
  have hsw (s : S) (i : I) (hi : i ∈ top s) : wS s*(b i:Q)=wT (delS s i) := by
    dsimp [wS,wT,coneWeight]
    rw [hdelS s i hi]
    have h := prod_erase_mul (top s) (fun j => (b j:Q)⁻¹) hi
    have hbi : (b i:Q) ≠ 0 := by exact_mod_cast hb i
    rw [←h]
    field_simp
  have htw (t : T) (i : I) (hi : i ∈ wall t) : wT t*(b i:Q)=wR (delT t i) := by
    dsimp [wT,wR,coneWeight]
    rw [hdelT t i hi]
    have h := prod_erase_mul (wall t) (fun j => (b j:Q)⁻¹) hi
    have hbi : (b i:Q) ≠ 0 := by exact_mod_cast hb i
    rw [←h]
    field_simp
  obtain ⟨hl,hd,hp,hw⟩ := fan_incidence_equalities top wall delS delT wS wT wR
      (fun i => (b i:Q)) B m hsw htw hdelS hSfiber hSfiberB hTfiber
  have hf := fan_coeffs_from_incidence (n:Q) wS wT wR AS BS AT B m hl hd hp hw
  have hc := weighted_fan_cancel wall delT wT wR (fun i => (b i:Q)) c m B htw hcfiber
  have hs0 (s : S) : (coneJet (top s) b).coeff 0 = wS s := (cone_jet_coeffs _ _ hb).1
  have hs1 (s : S) : (coneJet (top s) b).coeff 1 = wS s*(-(AS s+(n:Q))/2) := by
    have h := (cone_jet_coeffs (top s) b hb).2.1
    dsimp [wS,AS]
    rw [←hcardS s]
    exact h
  have hs2 (s : S) : (coneJet (top s) b).coeff 2 =
      wS s*((BS s-(n:Q))/12+((AS s+(n:Q))^2-(BS s+2*AS s+(n:Q)))/8) := by
    have h := (cone_jet_coeffs (top s) b hb).2.2
    dsimp [wS,AS,BS]
    rw [←hcardS s]
    exact h
  have ht0 (t : T) : (coneJet (wall t) b).coeff 0 = wT t := (cone_jet_coeffs _ _ hb).1
  have ht1 (t : T) : (coneJet (wall t) b).coeff 1 = -(wT t*(AT t+(n:Q)-1)/2) := by
    have h := (cone_jet_coeffs (wall t) b hb).2.1
    have hcard : ((wall t).card:Q) = (n:Q)-1 := by
      have hcast : ((wall t).card:Q)+1=(n:Q) := by exact_mod_cast hcardT t
      linarith
    dsimp [wT,AT]
    rw [h,hcard]
    ring
  have hr0 (r : R) : (coneJet (ridge r) b).coeff 0 = wR r := (cone_jet_coeffs _ _ hb).1
  dsimp
  unfold fanJet
  constructor
  · rw [coeff_add,coeff_add,coeff_X_mul_zero,coeff_X_pow_mul']
    norm_num
    exact sum_congr rfl (fun s _ => hs0 s)
  constructor
  · rw [coeff_add,coeff_add,coeff_X_mul,coeff_X_pow_mul']
    norm_num
    simp_rw [hs1,ht0]
    have h := hf.1
    change _ = -((n:Q) * (∑ s,wS s))/2
    rw [h]
    ring
  · rw [coeff_add,coeff_add,coeff_X_mul,coeff_X_pow_mul']
    norm_num
    simp_rw [hs2,ht1,hr0,sum_neg_distrib]
    have h := hf.2
    change _ = (3*(n:Q)^2-5*(n:Q))*(∑ s,wS s)/24 +
      (∑ t,(B t-∑ i ∈ wall t,c t i*(b i:Q))*wT t)/12
    rw [←sub_eq_add_neg,h]
    -- Group the two rank-two correction terms.
    rw [add_assoc,hc]
    ring

#print axioms finite_fan_jet
#print axioms fan_incidence_equalities
#print axioms cone_jet_coeffs
#print axioms fan_coeffs_from_incidence
#print axioms finite_product_jet
#print axioms centered_moment
#print axioms weighted_fan_cancel
#print axioms normalized_factor_jet
end Douai


