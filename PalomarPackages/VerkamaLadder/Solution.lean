module

public import LadderStandard
public import LadderFamilyEquality

@[expose] public section


set_option autoImplicit false
namespace VerkamaGeneral
open D5.S3.Combinatorics.Permutation.Verkama62Local

/-- For r=k+2≥3, forbidding the induced Cartesian ladder P_r □ K₂ in
a vertex-2-connected permutation inversion graph forces the coefficient
(3r−2)/(2r−2), with additive constant 3. -/
theorem result {n : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (π : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (havoid : ¬ HasCartesianLadder π (k+2))
    (hc : (valueGraph π).Connected)
    (hd : ∀ v, ((valueGraph π).induce {v}ᶜ).Connected) :
    (3*k+4)*n ≤ (2*k+2)*inversions π Finset.univ + 6*k+6 :=
  general_cartesian_ladder_bound k hk π hn havoid hc hd

/-- Arbitrarily large exact equality examples for every forbidden rung length. -/
theorem sharpness (k t : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    ∃ π : Equiv.Perm (Fin (2*((k+1)*t))),
      ¬ HasCartesianLadder π (k+2) ∧
      (valueGraph π).Connected ∧
      (∀ v, ((valueGraph π).induce {v}ᶜ).Connected) ∧
      inversions π Finset.univ + 3 = (3*k+4)*t :=
  VerkamaSharp.sharp_family k t hk ht

end VerkamaGeneral
#print axioms VerkamaGeneral.result

#print axioms VerkamaGeneral.sharpness
