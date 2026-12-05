module
public import BE1974Base
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section
namespace BenkoskiErdos1974
open Finset
open scoped Classical BigOperators

/-- The two exact, doubly exponential horizons. -/
def ordinaryLower (t : ℕ) : ℕ := 2^(2^(900*t))
def ordinaryUpper (t : ℕ) : ℕ := 2^(2^(1000*t))

noncomputable def harmMass (P : Finset ℕ) : ℝ := ∑ p ∈ P,(p:ℝ)⁻¹

def earlyPool (T t : ℕ) : Finset ℕ := primeWindow T (ordinaryLower t)
def latePool (t : ℕ) : Finset ℕ := primeWindow (ordinaryLower t) (ordinaryUpper t)

lemma ordinaryLower_ge (t : ℕ) : t ≤ ordinaryLower t := by
  have h₁ : t ≤ 2^t := Nat.lt_two_pow_self.le
  have h₂ : (2:ℕ)^t ≤ 2^(900*t) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h₃ : 2^(900*t) ≤ 2^(2^(900*t)) := Nat.lt_two_pow_self.le
  exact h₁.trans (h₂.trans h₃)

lemma ordinaryLower_pos (t : ℕ) : 0 < ordinaryLower t := by
  unfold ordinaryLower
  positivity

lemma ordinaryUpper_pos (t : ℕ) : 0 < ordinaryUpper t := by
  unfold ordinaryUpper
  positivity

lemma ordinaryLower_le_upper (t : ℕ) : ordinaryLower t ≤ ordinaryUpper t := by
  unfold ordinaryLower ordinaryUpper
  exact pow_le_pow_right₀ (by norm_num)
    (pow_le_pow_right₀ (by norm_num) (by omega))

lemma ordinaryPools_disjoint (T t : ℕ) : Disjoint (earlyPool T t) (latePool t) := by
  refine Finset.disjoint_left.mpr ?_
  intro p hp hq
  have h1 := (primeWindow_members hp).2.1
  have h2 := (primeWindow_members hq).1
  omega

lemma earlyPool_prime {T t p : ℕ} (hp : p ∈ earlyPool T t) : Nat.Prime p :=
  (primeWindow_members hp).2.2

lemma latePool_prime {t p : ℕ} (hp : p ∈ latePool t) : Nat.Prime p :=
  (primeWindow_members hp).2.2

lemma earlyPool_gt {T t p : ℕ} (hp : p ∈ earlyPool T t) : T < p :=
  (primeWindow_members hp).1

lemma latePool_gt {t p : ℕ} (hp : p ∈ latePool t) : ordinaryLower t < p :=
  (primeWindow_members hp).1

lemma earlyPool_le {T t p : ℕ} (hp : p ∈ earlyPool T t) : p ≤ ordinaryUpper t :=
  (primeWindow_members hp).2.1.trans (ordinaryLower_le_upper t)

lemma latePool_le {t p : ℕ} (hp : p ∈ latePool t) : p ≤ ordinaryUpper t :=
  (primeWindow_members hp).2.1

/-- The arithmetic estimate also used to force the full distinct product
to violate P. -/
lemma ordinary_linear_pow {t : ℕ} (ht : 3 ≤ t) : 2010*t+20 < (2:ℕ)^(5*t) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ht
  induction a with
  | zero => norm_num
  | succ a ih =>
      have hi := ih (by omega)
      rw [show 5*(3+(a+1))=5*(3+a)+5 by omega,pow_add]
      norm_num
      omega

lemma ordinary_bad_product {t : ℕ} (ht : 3 ≤ t) (S : Finset ℕ)
    (hc : S.card = 1005*t) (hp : ∀ p ∈ S, Nat.Prime p)
    (hy : ∀ p ∈ S, p ≤ ordinaryUpper t) : ¬ HasP (∏p∈S,p) := by
  intro hP
  let m : ℕ := ∏p∈S,p
  let r : ℕ := 1005*t
  let B : ℕ := 2^(1000*t)
  have hsf : Squarefree m := primeProd_squarefree S hp
  have hpfs : m.primeFactors = S := Nat.primeFactors_prod hp
  have hcard : m.divisors.card = 2^r := by
    rw [divisor_card_squarefree hsf,hpfs,hc]
  have hpig := hasP_pigeonhole (show HasP m from hP)
  rw [hcard] at hpig
  have hmb : m ≤ (ordinaryUpper t)^r := by
    change m ≤ (ordinaryUpper t)^(1005*t)
    rw [←hc]
    exact primeProd_le_pow hy
  have hm2 := Nat.pow_le_pow_left hmb 2
  have hp2 : ((ordinaryUpper t)^r)^2 = (2:ℕ)^(B*r*2) := by
    unfold ordinaryUpper
    dsimp [B]
    symm
    calc
      (2:ℕ)^(2^(1000*t)*r*2) = ((2:ℕ)^(2^(1000*t)*r))^2 :=
        pow_mul (2:ℕ) (2^(1000*t)*r) 2
      _ = (((2:ℕ)^(2^(1000*t)))^r)^2 :=
        congrArg (fun z : ℕ => z^2) (pow_mul (2:ℕ) (2^(1000*t)) r)
  have hpow : (2:ℕ)^(2^r) ≤ 2^(B*r*2+1) := calc
    _ ≤ divisorSubsetSum m.divisors+1 := hpig
    _ ≤ m^2+1 := Nat.add_le_add_right (divisor_sum_le_square m) 1
    _ ≤ ((ordinaryUpper t)^r)^2+1 := Nat.add_le_add_right hm2 1
    _ = 2^(B*r*2)+1 := by rw [hp2]
    _ ≤ 2^(B*r*2+1) := by
      rw [pow_add,pow_one]
      have hpos : 0 < (2:ℕ)^(B*r*2) := by positivity
      omega
  have he := (pow_le_pow_iff_right₀ (show (1:ℕ)<2 by norm_num)).mp hpow
  have hbpos : 0 < B := by unfold B; positivity
  have hlt : B*r*2+1 < 2^r := calc
    _ ≤ B*(2010*t+20) := by
      have hb : 1 ≤ B := by omega
      unfold r
      rw [show B*(1005*t)*2=B*(2010*t) by ring, mul_add]
      omega
    _ < B*2^(5*t) := Nat.mul_lt_mul_of_pos_left (ordinary_linear_pow ht) hbpos
    _ = 2^r := by
      unfold B r
      rw [←pow_add]
      congr 1
      omega
  omega

/-- Uniform exponential scale for the small late witness count. -/
def ordinaryRootCap (t : ℕ) : ℕ := 2^(2^(888*t+2))

lemma ordinary_small_root_ratio {t : ℕ} (ht : 3 ≤ t) :
    (ordinaryRootCap t : ℝ) * (2:ℝ)^(1005*t) * 6 /
      (ordinaryLower t : ℝ) ≤ 1/100 := by
  let A : ℕ := 2^(888*t+2)
  let B : ℕ := 2^(899*t)
  have ha : A ≤ B := by
    unfold A B
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hb : 1005*t+10 ≤ B := by
    have hh : 1005*t+10 ≤ 2^(5*t) := by have := ordinary_linear_pow ht; omega
    unfold B
    exact hh.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hab : A+1005*t+10 ≤ 2^(900*t) := by
    have hh : B*2 ≤ (2:ℕ)^(900*t) := by
      unfold B
      rw [←pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    omega
  have he : (2:ℕ)^(A+1005*t+10) ≤ ordinaryLower t := by
    unfold ordinaryLower
    exact pow_le_pow_right₀ (by norm_num) hab
  have hcast : (2:ℝ)^(A+1005*t+10) ≤ (ordinaryLower t:ℝ) := by exact_mod_cast he
  have hc : (ordinaryRootCap t:ℝ) = (2:ℝ)^A := by
    simp only [ordinaryRootCap,A,Nat.cast_pow,Nat.cast_ofNat]
  rw [hc]
  apply (div_le_iff₀ (by exact_mod_cast ordinaryLower_pos t)).2
  rw [pow_add,pow_add] at hcast
  norm_num at hcast
  nlinarith only [hcast,show (0:ℝ) ≤ (2:ℝ)^A * (2:ℝ)^(1005*t) by positivity]

end BenkoskiErdos1974
