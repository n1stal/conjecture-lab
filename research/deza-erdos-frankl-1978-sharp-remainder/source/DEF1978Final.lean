module
public import DEF1978Native
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DezaErdosFrankl1978

/-- Literal q+1-subfamily property, using actual finite subsets of the
uniform set family. -/
def LocalPair {α : Type*} [DecidableEq α] (q : ℕ) (L : Finset ℕ)
    (F : Finset (Finset α)) : Prop :=
  ∀ G : Finset (Finset α), G⊆F → G.card=q+1 →
    ∃ A∈G, ∃ B∈G, A≠B ∧ (A∩B).card∈L

theorem LocalPair_of_tripleGood {α : Type*} [DecidableEq α]
    {L : Finset ℕ} {F : Finset (Finset α)} (hg : TripleGood L F) :
    LocalPair 2 L F := by
  intro G hG hc
  obtain ⟨A,B,C,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hc
  have hA : A∈({A,B,C}:Finset (Finset α)) := by simp
  have hB : B∈({A,B,C}:Finset (Finset α)) := by simp
  have hC : C∈({A,B,C}:Finset (Finset α)) := by simp
  rcases hg A (hG hA) B (hG hB) C (hG hC) hab hac hbc with h|h|h
  · exact ⟨A,hA,B,hB,hab,h⟩
  · exact ⟨A,hA,C,hC,hac,h⟩
  · exact ⟨B,hB,C,hC,hbc,h⟩

/-- Even ground orders have actual n−1-row witnesses in the rank-four
base case. -/
theorem four_even_lower (m : ℕ) :
    ∃ F : Finset (Finset (Fin (8+2*m))),
      Uniform 4 F ∧ TripleGood {2} F ∧ F.card=8+2*m-1 := by
  refine ⟨nativeFamily m 1, nativeFamily_uniform m 1, ?_, ?_⟩
  · simpa only [allowedEven_one] using nativeFamily_tripleGood m 1
  · rw [nativeFamily_card,family_card_one]

/-- Actual family and exact all-r count, with safe negative binomial
indices. Algebraically equivalent to the inclusion-exclusion formula
in the private mathematical proof. -/
theorem native_exact_count (m r : ℕ) :
    ∃ F : Finset (Finset (Fin (8+2*m))),
      Uniform (2*r+2) F ∧ LocalPair 2 (allowedEven r) F ∧
      F.card + 4*shiftedChoose m r 2 + shiftedChoose m r 3 =
        2*(m+3).choose r + shiftedChoose m r 1 := by
  refine ⟨nativeFamily m r,nativeFamily_uniform m r,
    LocalPair_of_tripleGood (nativeFamily_tripleGood m r),?_⟩
  rw [nativeFamily_card,family_card_balance]

/-- Every number r of allowed intersection cardinalities needs an
Omega(n^(r−1)) lower remainder, already for q=2 and k=2r+2.
The baseline is the literal real product from Remark 4, and the
witness families exist at every sufficiently large even ground order. -/
theorem sharp_remainder_every_r (r : ℕ) (hr : 0<r) :
    ∃ c : ℝ, 0<c ∧ ∀ m : ℕ, 12*r+8≤m →
      ∃ F : Finset (Finset (Fin (8+2*m))),
        Uniform (2*r+2) F ∧ LocalPair 2 (allowedEven r) F ∧
        conjecturedBound (8+2*m) (2*r+2) 2 (allowedEven r) +
          c*((8+2*m:ℕ):ℝ)^(r-1) ≤ (F.card:ℝ) := by
  let C : ℕ := 2*8^(r-1)*(r-1).factorial
  have hC : 0<(C:ℝ) := by dsimp [C]; positivity
  refine ⟨(C:ℝ)⁻¹,inv_pos.mpr hC,?_⟩
  intro m hm
  refine ⟨nativeFamily m r,nativeFamily_uniform m r,
    LocalPair_of_tripleGood (nativeFamily_tripleGood m r),?_⟩
  have hnat : (8+2*m)^(r-1) ≤ C*((family m r).card-2*(m+3).choose r) :=
    remainder_power_lower hr hm
  have hpow : (((8+2*m:ℕ):ℝ))^(r-1) ≤
      (C:ℝ)*(((family m r).card-2*(m+3).choose r:ℕ):ℝ) := by
    exact_mod_cast hnat
  have hsub : 2*(m+3).choose r≤(family m r).card :=
    (remainder_strict hr hm).le
  rw [Nat.cast_sub hsub] at hpow
  have hdiv : (((8+2*m:ℕ):ℝ))^(r-1)/(C:ℝ) ≤
      ((family m r).card:ℝ)-((2*(m+3).choose r:ℕ):ℝ) :=
    (div_le_iff₀ hC).2 (by simpa only [mul_comm] using hpow)
  rw [div_eq_inv_mul] at hdiv
  rw [conjecturedBound_eq_choose (by omega),nativeFamily_card]
  linarith only [hdiv]

/-- The actual eventual conjecture printed by Deza, Erdős and Frankl in
1978, §4 Remark 4: omit their error term for every fixed k,q,L. -/
def Remark4Claim : Prop :=
  ∀ k q : ℕ, 0<k → 1<q → ∀ L : Finset ℕ, L.Nonempty →
    (∀ l∈L, l<k) → ∃ N : ℕ, ∀ n≥N,
      ∀ F : Finset (Finset (Fin n)), Uniform k F → LocalPair q L F →
        (F.card:ℝ)≤conjecturedBound n k q L

/-- Full NEGATIVE answer, at fixed k=4, q=2, L={2}, with arbitrarily
large actual ground sets. No finite exception threshold can repair it. -/
theorem deza_erdos_frankl1978_remark4_false : ¬Remark4Claim := by
  intro h
  obtain ⟨N,hN⟩ := h 4 2 (by decide) (by decide) {2}
    (by simp) (by simp)
  obtain ⟨F,hu,hg,hcard⟩ := four_even_lower N
  have hb := hN (8+2*N) (by omega) F hu (LocalPair_of_tripleGood hg)
  have he : conjecturedBound (8+2*N) 4 2 {2} =
      ((2*(N+3).choose 1:ℕ):ℝ) := by
    rw [←allowedEven_one]
    exact conjecturedBound_eq_choose (r:=1) (by omega)
  rw [he,hcard] at hb
  have hnat : 8+2*N-1≤2*(N+3).choose 1 := by exact_mod_cast hb
  rw [Nat.choose_one_right] at hnat
  omega

#print axioms deza_erdos_frankl1978_remark4_false
#print axioms sharp_remainder_every_r
#print axioms native_exact_count

end DezaErdosFrankl1978
