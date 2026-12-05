module
public import FYBase
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Data.Matrix.Mul

@[expose] public section
noncomputable section
namespace FYGeneric
open Finset
open scoped BigOperators Classical Matrix ComplexConjugate

variable {K : Type*} [Field K] [Fintype K] {n : ℕ}

/-- The sole character-existence input, built from a linear coordinate over the
prime subfield; full Pontryagin duality is not needed. -/
theorem exists_char_one (K : Type*) [Field K] [Fintype K] :
    ∃ χ : AddChar K ℂ, χ 1 ≠ 1 := by
  classical
  obtain ⟨p,hp⟩ := CharP.exists K
  letI : CharP K p := hp
  obtain ⟨_,hprime,_⟩ := FiniteField.card K p
  letI : Fact p.Prime := ⟨hprime⟩
  letI : Fact (1<p) := ⟨hprime.one_lt⟩
  letI : Algebra (ZMod p) K := ZMod.algebra K p
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one (ZMod p) (x := (1:K)) one_ne_zero
  let ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hz : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hprime.ne_zero
  let χ : AddChar (ZMod p) ℂ :=
    { toFun := fun a => ζ ^ a.val
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by
        simp only [ZMod.val_add, ← pow_eq_pow_mod _ hz.pow_eq_one, ← pow_add] }
  refine ⟨χ.compAddMonoidHom f.toAddMonoidHom, ?_⟩
  change ζ ^ (f 1).val ≠ 1
  have hp1 : 1 < p := hprime.one_lt
  simp only [hf, ZMod.val_one, pow_one]
  exact hz.ne_one hp1

def charK (K : Type*) [Field K] [Fintype K] : AddChar K ℂ :=
  Classical.choose (exists_char_one K)

theorem charK_one (K : Type*) [Field K] [Fintype K] : charK K 1 ≠ 1 :=
  Classical.choose_spec (exists_char_one K)

def phase (u x : V K n) : ℂ := charK K (u ⬝ᵥ x)
def coeff (A : Finset (V K n)) (u : V K n) : ℂ := ∑ x : A, phase u x.val

theorem phase_zero_left (x : V K n) : phase 0 x = 1 := by simp [phase]
theorem phase_zero_right (u : V K n) : phase u 0 = 1 := by simp [phase]
theorem phase_add_left (u v x : V K n) : phase (u+v) x = phase u x * phase v x := by
  simp [phase, add_dotProduct, AddChar.map_add_eq_mul]
theorem phase_add_right (u x y : V K n) : phase u (x+y) = phase u x * phase u y := by
  simp [phase, dotProduct_add, AddChar.map_add_eq_mul]
theorem phase_neg_left (u x : V K n) : phase (-u) x = conj (phase u x) := by
  simp [phase, neg_dotProduct, AddChar.map_neg_eq_conj]
theorem phase_neg_right (u x : V K n) : phase u (-x) = conj (phase u x) := by
  simp [phase, dotProduct_neg, AddChar.map_neg_eq_conj]
theorem phase_smul (t : K) (u x : V K n) : phase (t • u) x = phase u (t • x) := by
  simp [phase, smul_dotProduct, dotProduct_smul]
theorem phase_sum {J : Type*} (s : Finset J) (u : V K n) (x : J → V K n) :
    phase u (∑ i ∈ s, x i) = ∏ i ∈ s, phase u (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [phase_zero_right]
  | insert j s hj ih => simp [hj, phase_add_right, ih]

theorem coeff_neg (A : Finset (V K n)) (u : V K n) : coeff A (-u) = conj (coeff A u) := by
  simp [coeff, phase_neg_left]

theorem coeff_zero (A : Finset (V K n)) : coeff A 0 = A.card := by
  simp [coeff, phase_zero_left]

theorem orthog (x : V K n) : avgC (fun u => phase u x) = if x=0 then 1 else 0 := by
  classical
  by_cases hx : x = 0
  · subst x
    simp [avgC, phase_zero_right, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
  · have hloc : ∃ j, x j ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    obtain ⟨j,hj⟩ := hloc
    let χ : AddChar (V K n) ℂ :=
      { toFun := fun u => phase u x
        map_zero_eq_one' := phase_zero_left x
        map_add_eq_mul' := fun u v => phase_add_left u v x }
    have hχ : χ ≠ 0 := by
      intro hzero
      have hh := DFunLike.congr_fun hzero (Pi.single j (x j)⁻¹)
      apply charK_one K
      simpa [χ, phase, single_dotProduct, hj] using hh
    have hs := AddChar.sum_eq_zero_iff_ne_zero.mpr hχ
    simpa [avgC, χ, hx] using (congrArg (fun z : ℂ => z / (Fintype.card (V K n) : ℂ)) hs)

theorem parseval_A (A : Finset (V K n)) : avgR (fun u => ‖coeff A u‖^2) = A.card := by
  classical
  apply Complex.ofReal_injective
  rw [← avgC_ofReal]
  calc
    avgC (fun u => ((‖coeff A u‖^2 : ℝ) : ℂ))
        = avgC (fun u => ∑ x : A, ∑ y : A, phase u (x.val - y.val)) := by
            congr 1; funext u
            rw [Complex.ofReal_pow, ← Complex.mul_conj']
            simp [coeff, map_sum, Finset.sum_mul, Finset.mul_sum,
              sub_eq_add_neg, phase_add_right, phase_neg_right]
            exact Finset.sum_comm
    _ = ∑ x : A, ∑ y : A, (if x.val-y.val=0 then (1:ℂ) else 0) := by
            rw [avgC_sum]
            simp_rw [avgC_sum, orthog]
    _ = _ := by
            have hz (x y : A) : x.val-y.val=0 ↔ y=x := sub_eq_zero.trans ⟨fun h => Subtype.ext h.symm,fun h => congrArg Subtype.val h.symm⟩
            simp_rw [hz]
            simp

variable {J : Type*} [Fintype J]

def oneCount (A : Finset (V K n)) (a : J → K) : ℝ :=
  ∑ x : J → A, if lin a (fun i => (x i).val)=0 then 1 else 0
def twoCount (A : Finset (V K n)) (a b : J → K) : ℝ :=
  ∑ x : J → A, if lin a (fun i => (x i).val)=0 ∧ lin b (fun i => (x i).val)=0 then 1 else 0

theorem prodPhase_eq (u : V K n) (a : J → K) (x : J → V K n) :
    (∏ i, phase (a i • u) (x i)) = phase u (lin a x) := by
  simp only [lin, phase_sum, phase_smul]

theorem expansion_one (A : Finset (V K n)) (a : J → K) (u : V K n) :
    (∏ i, coeff A (a i • u)) = ∑ x : J → A, phase u (lin a (fun i => (x i).val)) := by
  simp only [coeff, Fintype.prod_sum, prodPhase_eq]
theorem expansion_two (A : Finset (V K n)) (a b : J → K) (u v : V K n) :
    (∏ i, coeff A (a i • u + b i • v)) =
      ∑ x : J → A, phase u (lin a (fun i => (x i).val)) *
                      phase v (lin b (fun i => (x i).val)) := by
  simp only [coeff, Fintype.prod_sum, phase_add_left, Finset.prod_mul_distrib, prodPhase_eq]

theorem count_one_identity (A : Finset (V K n)) (a : J → K) :
    avgC (fun u => ∏ i, coeff A (a i • u)) = (oneCount A a : ℂ) := by
  simp_rw [expansion_one]
  rw [avgC_sum]
  simp [oneCount, orthog, apply_ite]

theorem count_two_identity (A : Finset (V K n)) (a b : J → K) :
    avgC (fun u => avgC (fun v => ∏ i, coeff A (a i • u + b i • v))) =
      (twoCount A a b : ℂ) := by
  simp only [expansion_two, avgC_sum, avgC_mul_left, avgC_mul_right, orthog]
  simp [twoCount, apply_ite, ite_and]
  apply Finset.sum_congr rfl
  intro x hx
  split_ifs <;> rfl

theorem count_two_norm_le (A : Finset (V K n)) (a b : J → K) :
    twoCount A a b ≤ avgR (fun u => avgR (fun v => ∏ i, ‖coeff A (a i • u+b i • v)‖)) := by
  have hn : 0 ≤ twoCount A a b := by unfold twoCount; positivity
  calc
    twoCount A a b = ‖((twoCount A a b:ℝ):ℂ)‖ := by simp [Real.norm_eq_abs, abs_of_nonneg hn]
    _ = _ := congrArg (fun z : ℂ => ‖z‖) (count_two_identity A a b).symm
    _ ≤ _ := norm_avgC_le _
    _ ≤ _ := avgR_mono fun u => by simpa [norm_prod] using norm_avgC_le (fun v =>
                  ∏ i, coeff A (a i • u + b i • v))

theorem energy_eq (A : Finset (V K n)) (k : ℕ) :
    oneCount A (signs K k) = avgR (fun u => ‖coeff A u‖^(2*k)) := by
  apply Complex.ofReal_injective
  rw [← avgC_ofReal, ← count_one_identity]
  congr 1; funext u
  simp [signs, Fintype.prod_sum_type, coeff_neg, ← mul_pow, Complex.mul_conj',
    Complex.ofReal_pow, pow_mul]

end FYGeneric
