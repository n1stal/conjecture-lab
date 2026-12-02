module

public import LadderFamilySharp

@[expose] public section

set_option autoImplicit false
namespace VerkamaSharp
open D5.S3.Combinatorics.Permutation.Verkama62Local

/-- Exact extremal inversion graph for every rung length and every positive number of blocks. -/
theorem sharp_family (k t : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    ∃ π : Equiv.Perm (Fin (2*((k+1)*t))),
      ¬ HasCartesianLadder π (k+2) ∧
      (valueGraph π).Connected ∧
      (∀ v, ((valueGraph π).induce {v}ᶜ).Connected) ∧
      inversions π Finset.univ + 3 = (3*k+4)*t := by
  let N := (k+1)*t
  have hN : 2 ≤ N := by dsimp [N]; nlinarith
  let π := familyPerm hk hN
  have hc := family_connected hk hN
  refine ⟨π,family_avoids hk hN,hc.1,hc.2,?_⟩
  have he := (family_prefix hk hN N hN le_rfl).2
  rw [prefix_all hN] at he
  have hmod : N%(k+1)=0 := by simp [N]
  have hp : N-1+1=N := Nat.sub_add_cancel (by omega)
  have hh := Nat.succ_div_of_mod_eq_zero (a:=N-1) (b:=k+1) (by rw [hp];exact hmod)
  rw [hp] at hh
  have hdiv : N/(k+1)=t := by dsimp [N]; simp
  rw [hdiv] at hh
  change inversions π Finset.univ + 3 = (3*k+4)*t
  rw [he]
  have hmul : 3*N+t=(3*k+4)*t := by dsimp [N]; ring
  omega

#print axioms sharp_family
end VerkamaSharp
