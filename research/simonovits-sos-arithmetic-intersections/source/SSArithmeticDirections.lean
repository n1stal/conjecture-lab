module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Ring

/-! The modular direction bound.  Reduction relative to a single chosen
direction avoids any p-adic valuation machinery: all numerators and
denominators of the reduced ratios are below Bertrand's prime. -/

@[expose] public section

namespace SimonovitsSos

private def num (a b : ℕ) : ℕ := a / Nat.gcd a b
private def den (a b : ℕ) : ℕ := b / Nat.gcd a b

private theorem num_mul_gcd (a b : ℕ) : num a b * Nat.gcd a b = a := by
  exact Nat.div_mul_cancel (Nat.gcd_dvd_left a b)

private theorem den_mul_gcd (a b : ℕ) : den a b * Nat.gcd a b = b := by
  exact Nat.div_mul_cancel (Nat.gcd_dvd_right a b)

private theorem quotient_cross (a b : ℕ) : num a b * b = den a b * a := by
  calc
    num a b * b = num a b * (den a b * Nat.gcd a b) := by rw [den_mul_gcd]
    _ = den a b * (num a b * Nat.gcd a b) := by ac_rfl
    _ = den a b * a := by rw [num_mul_gcd]

private theorem quotient_relation (a b c : ℕ) (hc : 0 < c) :
    num a c * den b c * den a b = num b c * den a c * num a b := by
  apply Nat.mul_right_cancel hc
  calc
    (num a c * den b c * den a b) * c =
        (den b c * den a b) * (num a c * c) := by ac_rfl
    _ = (den b c * den a b) * (den a c * a) := by rw [quotient_cross a c]
    _ = (den b c * den a c) * (den a b * a) := by ac_rfl
    _ = (den b c * den a c) * (num a b * b) := by rw [← quotient_cross a b]
    _ = (den a c * num a b) * (den b c * b) := by ac_rfl
    _ = (den a c * num a b) * (num b c * c) := by rw [← quotient_cross b c]
    _ = (num b c * den a c * num a b) * c := by ac_rfl

private theorem num_pos {a b : ℕ} (ha : 0 < a) : 0 < num a b :=
  Nat.div_pos (Nat.gcd_le_left b ha) (Nat.gcd_pos_of_pos_left b ha)

private theorem den_pos {a b : ℕ} (hb : 0 < b) : 0 < den a b := by
  unfold den
  rw [Nat.gcd_comm]
  exact Nat.div_pos (Nat.gcd_le_left a hb) (Nat.gcd_pos_of_pos_left a hb)

/-- An explicit residue injection from a mutually compatible set of
directions into a prime field, for any prime greater than the quotient bound. -/
theorem directions_le_prime {H p : ℕ} (hp : p.Prime) (hHp : H < p)
    (D : Finset ℕ) (hpos : ∀ d ∈ D, 0 < d)
    (hquot : ∀ d ∈ D, ∀ e ∈ D, d / Nat.gcd d e ≤ H) :
    D.card ≤ p := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain hEmpty | ⟨c,hc⟩ := D.eq_empty_or_nonempty
  · simp [hEmpty]
  have hc0 : 0 < c := hpos c hc
  have hnLt (a : ℕ) (ha : a ∈ D) (b : ℕ) (hb : b ∈ D) : num a b < p :=
    lt_of_le_of_lt (hquot a ha b hb) hHp
  have hdLt (a : ℕ) (ha : a ∈ D) (b : ℕ) (hb : b ∈ D) : den a b < p := by
    unfold den
    rw [Nat.gcd_comm]
    exact lt_of_le_of_lt (hquot b hb a ha) hHp
  have castNZ (x : ℕ) (hx0 : 0 < x) (hxp : x < p) : (x : ZMod p) ≠ 0 := by
    intro hx
    have he := congrArg ZMod.val hx
    simp only [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hxp] at he
    omega
  have hnNZ (a : ℕ) (ha : a ∈ D) (b : ℕ) (hb : b ∈ D) :
      (num a b : ZMod p) ≠ 0 :=
    castNZ _ (num_pos (b := b) (hpos a ha)) (hnLt a ha b hb)
  have hdNZ (a : ℕ) (ha : a ∈ D) (b : ℕ) (hb : b ∈ D) :
      (den a b : ZMod p) ≠ 0 :=
    castNZ _ (den_pos (a := a) (hpos b hb)) (hdLt a ha b hb)
  let f : ℕ → ZMod p := fun a => (num a c : ZMod p) / (den a c : ZMod p)
  have hinj : Set.InjOn f (D : Set ℕ) := by
    intro a ha b hb he
    have haD : a ∈ D := ha
    have hbD : b ∈ D := hb
    change (num a c : ZMod p) / (den a c : ZMod p) =
      (num b c : ZMod p) / (den b c : ZMod p) at he
    have hcEq : (num a c : ZMod p) * (den b c : ZMod p) =
        (num b c : ZMod p) * (den a c : ZMod p) :=
      (div_eq_div_iff (hdNZ a haD c hc) (hdNZ b hbD c hc)).mp he
    have hrel : (num a c : ZMod p) * (den b c : ZMod p) * (den a b : ZMod p) =
        (num b c : ZMod p) * (den a c : ZMod p) * (num a b : ZMod p) := by
      simpa only [Nat.cast_mul] using
        congrArg (fun x : ℕ => (x : ZMod p)) (quotient_relation a b c hc0)
    rw [← hcEq] at hrel
    have hz : (den a b : ZMod p) = (num a b : ZMod p) :=
      mul_left_cancel₀ (mul_ne_zero (hnNZ a haD c hc) (hdNZ b hbD c hc)) hrel
    have hmod := (ZMod.natCast_eq_natCast_iff' (den a b) (num a b) p).mp hz
    rw [Nat.mod_eq_of_lt (hdLt a haD b hbD), Nat.mod_eq_of_lt (hnLt a haD b hbD)] at hmod
    calc
      a = num a b * Nat.gcd a b := (num_mul_gcd a b).symm
      _ = den a b * Nat.gcd a b := by rw [hmod]
      _ = b := den_mul_gcd a b
  have hcard : D.card ≤ (Finset.univ : Finset (ZMod p)).card :=
    Finset.card_le_card_of_injOn f (by intro _ _; exact Finset.mem_univ _) hinj
  simpa only [Finset.card_univ, ZMod.card] using hcard

/-- The number of compatible positive integer directions is at most twice
the common upper bound for pairwise reduced quotients. -/
theorem directions_le_two_mul {H : ℕ} (hH : 0 < H) (D : Finset ℕ)
    (hpos : ∀ d ∈ D, 0 < d)
    (hquot : ∀ d ∈ D, ∀ e ∈ D, d / Nat.gcd d e ≤ H) :
    D.card ≤ 2*H := by
  obtain ⟨p,hp,hlt,hle⟩ := Nat.exists_prime_lt_and_le_two_mul H hH.ne'
  exact (directions_le_prime hp hlt D hpos hquot).trans hle

/-- A deliberately generous form used by the near-progression bucket proof. -/
theorem directions_le {H : ℕ} (hH : 0 < H) (D : Finset ℕ)
    (hpos : ∀ d ∈ D, 0 < d)
    (hquot : ∀ d ∈ D, ∀ e ∈ D, d / Nat.gcd d e ≤ H) :
    D.card ≤ 4*H := by
  have hh := directions_le_two_mul hH D hpos hquot
  omega

#print axioms directions_le
end SimonovitsSos
