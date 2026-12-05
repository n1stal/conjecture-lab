module
public import FYBase
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.CharP.Two
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace FYGeneric
open Finset Filter
open scoped BigOperators Classical Topology

/-- A binary affine geometry inside the extension-field vector space. -/
def binaryEmbed (K : Type*) [Field K] (n : ℕ) : (Fin n → Bool) ↪ V K (n+1) where
  toFun f := Fin.cases 1 (fun j => if f j then 1 else 0)
  inj' := by
    intro f g h
    funext j
    have hh := congrFun h j.succ
    cases hf : f j <;> cases hg : g j <;> simp_all

def binaryAffine (K : Type*) [Field K] (n : ℕ) : Finset (V K (n+1)) :=
  Finset.univ.map (binaryEmbed K n)

theorem binary_card (K : Type*) [Field K] (n : ℕ) : (binaryAffine K n).card=2^n := by
  simp [binaryAffine, Fintype.card_pi_const]

theorem binary_coords {K : Type*} [Field K] {n : ℕ} {x : V K (n+1)}
    (hx : x ∈ binaryAffine K n) : x 0=1 ∧ ∀ j, (x j)^2=x j := by
  obtain ⟨f,_,rfl⟩ := Finset.mem_map.mp hx
  constructor
  · rfl
  · intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp [binaryEmbed]
    · cases h : f l <;> simp [binaryEmbed, h]

/-- Not even a non-affine odd generic circuit exists inside this configuration. -/
theorem binary_no_odd {K : Type*} [Field K] [CharP K 2] (n k : ℕ)
    (b : Fin (2*k+1) → K) (hb : ∀ i, b i≠0)
    (x : Fin (2*k+1) → binaryAffine K n) :
    ¬ Generic b (fun i => (x i).val) := by
  rintro ⟨h0,hG⟩
  have hc i := binary_coords (x i).property
  have hlin (j : Fin (n+1)) : (∑ i, b i * (x i).val j) = 0 := by
    have hh := congrFun h0 j
    simpa [lin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hh
  have hrel : lin (fun i => b i^2) (fun i => (x i).val)=0 := by
    funext j
    have h := congrArg (frobenius K 2) (hlin j)
    simpa [lin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
      map_mul, frobenius_def, (hc _).2] using h
  obtain ⟨t,ht⟩ := hG _ hrel
  have hsame (i : Fin (2*k+1)) : b i=t :=
    mul_right_cancel₀ (hb i) (by simpa [sq] using ht i)
  have ht0 : t≠0 := by rw [← hsame 0]; exact hb 0
  have hfirst := hlin 0
  simp only [hsame, (hc _).1, mul_one, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
    CharTwo.two_eq_zero, zero_mul, zero_add, one_mul] at hfirst
  exact ht0 hfirst

/-- No generic tuple for *any* affine equation with every coefficient nonzero. -/
def AvoidsOdd {K : Type*} [Field K] {n : ℕ} (k : ℕ) (A : Finset (V K n)) : Prop :=
  ∀ (b : Fin (2*k+1) → K), (∀ i, b i ≠ 0) → ∑ i, b i = 0 →
    ∀ x : Fin (2*k+1) → A, ¬ Generic b (fun i => (x i).val)

theorem binary_avoids (K : Type*) [Field K] [CharP K 2] (n k : ℕ) :
    AvoidsOdd k (binaryAffine K n) := fun b hb _ x => binary_no_odd n k b hb x

/-- Simple represented linear configuration: no zero point, and no two
distinct points are scalar multiples. -/
def SimpleConfig {K : Type*} [Field K] {n : ℕ} (A : Finset (V K n)) : Prop :=
  (∀ x ∈ A, x ≠ 0) ∧ ∀ x ∈ A, ∀ y ∈ A, ∀ t : K, t • x = y → x = y

theorem binary_simple (K : Type*) [Field K] (n : ℕ) : SimpleConfig (binaryAffine K n) := by
  constructor
  · intro x hx hzero
    have hh := (binary_coords hx).1
    rw [hzero] at hh
    exact zero_ne_one hh
  · intro x hx y hy t ht
    have he := congrFun ht 0
    have h1 : t = 1 := by
      simpa only [Pi.smul_apply, smul_eq_mul, (binary_coords hx).1,
        (binary_coords hy).1, mul_one] using he
    simpa [h1] using ht

/-- Any proposed uniform-in-dimension exponent for q=4 must be at least one half
in the N-exponent, EVEN at a single fixed k.  Finite exceptional dimensions and
constants depending on k are allowed. -/
theorem exponent_ceiling (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (hK : Fintype.card K=4) (k : ℕ) {δ C : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, ∀ A : Finset (V K n), SimpleConfig A → AvoidsOdd k A →
      (A.card:ℝ) ≤ C*(Fintype.card (V K n):ℝ)^(1-δ)) : δ ≤ 1/2 := by
  by_contra! hδ
  let b := (4:ℝ)^(1-δ)
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hb2 : b<2 := by
    have hhalf : (4:ℝ)^(1/(2:ℝ))=2 := by rw [← Real.sqrt_eq_rpow]; exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
    rw [← hhalf]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hr : 1<(2:ℝ)/b := (one_lt_div hb).mpr hb2
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (C*b) hr
  obtain ⟨n0,hn0⟩ := Filter.eventually_atTop.1 h
  let m := max n0 j
  have hh := hn0 (m+1) (show n0 ≤ m+1 by dsimp [m]; omega)
      (binaryAffine K m) (binary_simple K m) (binary_avoids K m k)
  have hbound : (2:ℝ)^m ≤ C * b^(m+1) := by
    simpa [binary_card, V, Fintype.card_pi_const, hK, b, ← Real.rpow_natCast_mul,
      ← Real.rpow_mul_natCast, mul_comm (↑m+1:ℝ)] using hh
  have hcontra : ((2:ℝ)/b)^m ≤ C*b := by
    rw [div_pow]
    apply (div_le_iff₀ (pow_pos hb m)).mpr
    simpa [pow_succ, mul_assoc, mul_comm b, mul_left_comm] using hbound
  have hmon : ((2:ℝ)/b)^j ≤ ((2:ℝ)/b)^m :=
    pow_le_pow_right₀ hr.le (le_max_right _ _)
  linarith

/-- Literal counterexample to the universal question, at the concrete field F₄.
No assertion is made for prime fields of odd characteristic. -/
theorem question_eight_two :
    ¬ ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 1) ∧
       ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
         ∀ A : Finset (V (GaloisField 2 2) n), SimpleConfig A → AvoidsOdd k A →
           (A.card:ℝ) ≤ C*((4:ℝ)^n)^(1-δ k) := by
  let K := GaloisField 2 2
  letI : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K=4 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 2 (by decide)
  rintro ⟨δ,ht,h⟩
  have hev : ∀ᶠ k in atTop, (1:ℝ)/2 < δ k := ht.eventually (eventually_gt_nhds (by norm_num))
  obtain ⟨k,hk,hδ⟩ := (hev.and (eventually_ge_atTop (1:ℕ))).exists
  obtain ⟨C,hC⟩ := h k hδ
  have hh : δ k ≤ 1/2 := exponent_ceiling K hK k (C:=C) (by
    simpa [V, Fintype.card_pi_const, hK] using hC)
  linarith

end FYGeneric
