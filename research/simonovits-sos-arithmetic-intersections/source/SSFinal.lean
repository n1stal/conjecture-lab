module
public import SSResidual
public import SSNearTotal
@[expose] public section
namespace SimonovitsSos
open Finset
open scoped Classical

/-- Uniform O(n^(3/2)) for arbitrary families of nonprogressions with pairwise
progression intersections of size at least 2. Original question:
Simonovits–T. Sós (1980), Theorem 5.2 Remark (ii); (1981), Theorem 2, (3).
No common anchor or individual row-length restriction is assumed. -/
theorem crooked_progression_intersections_three_halves : SimonovitsSosBound := by
  obtain ⟨A,hA⟩:=small_ref_total
  obtain ⟨B,hB⟩:=residual_total
  obtain ⟨C,hC⟩:=near_total
  let D:=2^16384
  refine ⟨D+A+B+C,?_⟩
  intro n F hF
  classical
  by_cases hn : 128≤n.sqrt
  · rcases F.eq_empty_or_nonempty with hf|hf
    · simp [hf]
    obtain ⟨R,hRF,hmin⟩:=F.exists_min_image Finset.card hf
    by_cases hr : 128≤R.card
    · have hnear:=hC n F hF R hRF hmin hr
      have hres:=hB hF hn R hRF hmin hr
      have he:=Finset.card_filter_add_card_filter_not (s:=F) (fun S=>NearCount n R S)
      have hh := Nat.add_le_add hnear hres
      rw [he] at hh
      calc F.card ≤ _ := hh
           _ ≤ _ := by
             rw [←Nat.add_mul,←Nat.add_mul]
             apply Nat.mul_le_mul_right
             apply Nat.mul_le_mul_right
             omega
    · exact (hA hF R hRF (by omega)).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  · have hn' : n < 128*128 := Nat.sqrt_lt.mp (by omega)
    have hc:=Finset.card_le_card hF.1.1
    have hc' : F.card≤2^n := by simpa using hc
    have hpow : 2^n≤D := Nat.pow_le_pow_right (by decide) (by omega)
    exact (hc'.trans hpow).trans (by
      calc D ≤ D+A+B+C := by omega
           _ ≤ (D+A+B+C)*(n+1)*(n.sqrt+1) := by
                exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega)))

/-- Equivalent integer certificate, namely the square of the number of members is O(n³). -/
theorem crooked_card_square_bound : ∃ K : ℕ, ∀ n (F : Finset (Finset ℕ)),
    0<n → Admissible n F → F.card^2 ≤ K*n^3 := by
  obtain ⟨C,hC⟩:=crooked_progression_intersections_three_halves
  refine ⟨16*C^2,?_⟩
  intro n F hn hF
  have hq : 1≤n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hn' : n+1≤2*n := by omega
  have hq' : n.sqrt+1≤2*n.sqrt := by omega
  have hb:= (hC n F hF).trans (Nat.mul_le_mul (Nat.mul_le_mul_left C hn') hq')
  calc F.card^2 ≤ (C*(2*n)*(2*n.sqrt))^2 := Nat.pow_le_pow_left hb 2
       _ = (16*C^2*n^2)*(n.sqrt*n.sqrt) := by ring
       _ ≤ (16*C^2*n^2)*n := Nat.mul_le_mul_left _ (Nat.sqrt_le n)
       _ = _ := by ring

/-- Exact, root-free little-o formulation answering whether exponent 5/3 is sharp:
for each fixed multiplier, the sixth power of the family size is eventually smaller
than n^10 by at least that multiplier, uniformly over *all* admissible families. -/
theorem exponent_five_thirds_not_sharp : ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    ∀ F : Finset (Finset ℕ), Admissible n F → M*F.card^6<n^10 := by
  obtain ⟨K,hK⟩:=crooked_card_square_bound
  intro M
  refine ⟨M*K^3+1,?_⟩
  intro n hn F hF
  have hp : 0<n := by omega
  have h := Nat.pow_le_pow_left (hK n F hp hF) 3
  calc M*F.card^6 = M*(F.card^2)^3 := by ring
       _ ≤ M*(K*n^3)^3 := Nat.mul_le_mul_left M h
       _ = (M*K^3)*n^9 := by ring
       _ < n*n^9 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
       _ = n^10 := by ring

#print axioms crooked_progression_intersections_three_halves
#print axioms crooked_card_square_bound
#print axioms exponent_five_thirds_not_sharp
end SimonovitsSos
