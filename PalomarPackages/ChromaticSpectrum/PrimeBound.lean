module
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section
namespace ChromaticSpectrum
open scoped BigOperators
def primesLE (x : ℕ) : Finset ℕ := (Finset.range (x+1)).filter Nat.Prime

@[simp] theorem mem_primesLE {x p : ℕ} : p∈primesLE x ↔ p≤x ∧ p.Prime := by
  simp [primesLE]

theorem central_lower (n : ℕ) : 2^n≤Nat.centralBinom n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc := Nat.succ_mul_centralBinom_succ n
    have h1 : (n+1)*(2*Nat.centralBinom n)≤(n+1)*Nat.centralBinom (n+1) := by
      rw [hc]
      have h : n+1≤2*n+1 := by omega
      calc
        _ ≤ (2*n+1)*(2*Nat.centralBinom n) := Nat.mul_le_mul_right _ h
        _ = _ := by ring
    have h2 : 2*Nat.centralBinom n≤Nat.centralBinom (n+1) := Nat.le_of_mul_le_mul_left h1 (by omega)
    rw [pow_succ]
    omega

theorem prime_count_power (n : ℕ) (hn : 0<n) :
    2^n≤(2*n)^((primesLE (2*n)).card) := by
  let b := Nat.centralBinom n
  have hb : b≠0 := Nat.centralBinom_ne_zero n
  have hpow (p : ℕ) : p^(b.factorization p)≤2*n := by
    exact Nat.pow_factorization_choose_le (n:=2*n) (k:=n) (p:=p) (by omega)
  have hsubset : b.factorization.support⊆primesLE (2*n) := by
    intro p hp
    have hpF : p∈b.primeFactors := by simpa using hp
    have hprime := Nat.prime_of_mem_primeFactors hpF
    have hexp : 1≤b.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hp1 : 1≤p := hprime.one_lt.le
    have hle : p≤p^(b.factorization p) := by
      calc
        p=p^1 := by simp
        _≤_ := Nat.pow_le_pow_right hp1 hexp
    exact mem_primesLE.mpr ⟨hle.trans (hpow p),hprime⟩
  calc
    2^n≤b := central_lower n
    _=∏ p∈b.factorization.support,p^(b.factorization p) := (Nat.prod_factorization_pow_eq_self hb).symm
    _≤∏ _p∈b.factorization.support,2*n := by
      apply Finset.prod_le_prod
      intro p _
      exact hpow p
    _=(2*n)^b.factorization.support.card := by simp
    _≤(2*n)^((primesLE (2*n)).card) := Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsubset)

end ChromaticSpectrum
