module
public import FlipEigen
@[expose] public section
open Finset Matrix Polynomial
open scoped Kronecker ComplexConjugate ComplexOrder
namespace HildebrandPhysical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]

def pairWeight (s : ι → ℝ) (p : ι×ι) : ℝ :=
  if p.1 ≤ p.2 then s p.1 * s p.2 else -(s p.1*s p.2)

theorem complex_pairWeight (s : ι → ℝ) (p : ι×ι) :
    (pairWeight s p : ℂ) = sgnPair p * ((s p.1:ℂ)*(s p.2:ℂ)) := by
  by_cases h : p.1 ≤ p.2 <;> simp [pairWeight,sgnPair,h]

theorem pure_pt_characteristic (B : Matrix κ ι ℂ)
    (hd : Fintype.card ι ≤ Fintype.card κ) :
    ∃ s : ι → ℝ, (∀ i,0≤s i) ∧
     (pt (pure B)).charpoly =
      X ^ (Fintype.card (ι×κ) - Fintype.card (ι×ι)) *
      ∏ p : ι×ι, (X-C ((pairWeight s p : ℝ):ℂ)) := by
  let hps := Matrix.posSemidef_conjTranspose_mul_self B
  let s := fun i : ι => Real.sqrt (hps.isHermitian.eigenvalues i)
  refine ⟨s,fun _ => Real.sqrt_nonneg _,?_⟩
  have hs : (fun i => (hps.isHermitian.eigenvalues i : ℂ)) =
      fun i => ((s i : ℂ)^2) := by
    ext i
    exact_mod_cast (Real.sq_sqrt (hps.eigenvalues_nonneg i)).symm
  rw [pure_pt_charpoly_reduce B hd,conjugate_swap_gram hps.isHermitian,hs,
      root_swap_charpoly,flip_charpoly]
  simp_rw [complex_pairWeight]

/-- A diagonal bipartite amplitude in arbitrarily rectangular dimensions realizes, in
particular, every signed real Schmidt list. No inversion of zero singular values. -/
def diagAmp {m n : ℕ} (h : m ≤ n) (v : Fin m → ℝ) :
    Matrix (Fin n) (Fin m) ℂ := fun a i =>
  if a=Fin.castLE h i then (v i : ℂ) else 0

theorem diagAmp_gram {m n : ℕ} (h : m ≤ n) (v : Fin m → ℝ) :
    (diagAmp h v)ᴴ * (diagAmp h v) =
      diagonal (fun i => (v i : ℂ)^2) := by
  ext i j; by_cases e : i=j
  · subst j
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,diagAmp,ite_mul,mul_ite, apply_ite, pow_two]
  · simp [Matrix.mul_apply,Matrix.conjTranspose_apply,diagAmp,ite_mul,mul_ite,apply_ite,e,Ne.symm e, Matrix.diagonal_apply]

theorem diagAmp_characteristic {m n : ℕ} (h : m ≤ n) (v : Fin m → ℝ) :
    (pt (pure (diagAmp h v))).charpoly =
      X ^ (m*(n-m)) * ∏ p : Fin m×Fin m, (X-C ((pairWeight v p : ℝ):ℂ)) := by
  rw [pure_pt_charpoly_reduce,diagAmp_gram,root_swap_charpoly,flip_charpoly]
  · simp only [Fintype.card_prod,Fintype.card_fin,Nat.mul_sub,complex_pairWeight]
  · simpa using h

end
end HildebrandPhysical

