module

public import PancakeOneCharge
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

-- These six options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Pancake
open scoped BigOperators ComplexConjugate ComplexOrder
open Finset Complex Matrix
noncomputable section
set_option maxHeartbeats 1000000

def natD (n:ℕ):Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i=>((i.val+ 1:ℕ):ℂ))

def natH (n:ℕ):Matrix (Fin n) (Fin n) ℂ :=
  fun i j=>if n-1≤ i.val+ j.val then 1 else 0

def natA (n:ℕ):Matrix (Fin n) (Fin n) ℂ:=natD n+ natH n

theorem natD_hermitian (n:ℕ):(natD n).IsHermitian:=by
  apply Matrix.IsHermitian.ext
  intro i j
  by_cases h:i=j
  · subst j; simp [natD]
  · simp [natD,Matrix.diagonal_apply_ne _ h,Matrix.diagonal_apply_ne _ (Ne.symm h)]

theorem natH_hermitian (n:ℕ):(natH n).IsHermitian:=by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [natH,Nat.add_comm]

theorem natA_hermitian (n:ℕ):(natA n).IsHermitian:=by
  exact (natD_hermitian n).add (natH_hermitian n)

def naturalNorm {n:ℕ}(v:Fin n→ℂ):ℝ :=
  (∑ i,conj (v i)*v i).re
def naturalEnergy {n:ℕ}(c:ℝ)(v:Fin n→ℂ):ℝ :=
  (∑ i,conj (v i)*naturalMat c v i).re

theorem naturalMat_neg_one {n:ℕ}(v:Fin n→ℂ):
    naturalMat (-1) v=natA n *ᵥ v:=by
  funext i
  unfold naturalMat natA
  rw [Matrix.add_mulVec]
  simp [natD,natH,Matrix.diagonal,Matrix.mulVec,dotProduct,Finset.sum_ite]

theorem natural_energy_neg_one {n:ℕ}(v:Fin n→ℂ):
    naturalEnergy (-1) v=(dotProduct (star v) (natA n *ᵥ v)).re:=by
  rw [naturalEnergy,naturalMat_neg_one]
  rfl

def minEig {n:ℕ}(A:Matrix (Fin n) (Fin n) ℂ)(hA:A.IsHermitian):ℝ :=
  if hn:0< n then (Finset.univ.image hA.eigenvalues).min' ((Finset.univ_nonempty_iff.mpr ⟨⟨0,hn⟩⟩).image _) else 0

theorem minEig_le {n:ℕ}(A:Matrix (Fin n) (Fin n) ℂ)(hA:A.IsHermitian)(i:Fin n):
    minEig A hA≤ hA.eigenvalues i:=by
  unfold minEig
  rw [dite_eq_left (by have h:=i.isLt;omega)]
  exact Finset.min'_le _ _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

theorem minEig_attains {n:ℕ}(hn:0< n)(A:Matrix (Fin n) (Fin n) ℂ)(hA:A.IsHermitian):
    ∃i:Fin n,hA.eigenvalues i=minEig A hA:=by
  unfold minEig
  rw [dite_eq_left hn]
  exact mem_image.mp (Finset.min'_mem _ _) |>.imp (fun i hi=>hi.2)

theorem lower_psd {n:ℕ}(A:Matrix (Fin n) (Fin n) ℂ)(hA:A.IsHermitian)
    (a:ℝ)(ha:∀i,a≤ hA.eigenvalues i):
    (A-(a:ℂ) • (1:Matrix (Fin n) (Fin n) ℂ)).PosSemidef :=by
  let U:=hA.eigenvectorUnitary
  let T:=Matrix.diagonal (fun i:Fin n=>((hA.eigenvalues i-a:ℝ):ℂ))
  have hT:T.PosSemidef:=Matrix.PosSemidef.diagonal (by
    intro i
    exact Complex.nonneg_iff.mpr ⟨by simp;linarith [ha i],by simp⟩)
  have hEq:A-(a:ℂ) • (1:Matrix (Fin n) (Fin n) ℂ)=
      Unitary.conjStarAlgAut ℂ _ U T:=by
    have hD:T=Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) - (a:ℂ) • (1:Matrix (Fin n) (Fin n) ℂ):=by
      ext i j
      by_cases h:i=j
      · subst j; simp [T,Matrix.diagonal_apply_eq]
      · simp [T,h]
    rw [hD,map_sub,←hA.spectral_theorem]
    simp
  rw [hEq]
  exact hT.mul_mul_conjTranspose_same _

theorem minEig_form_lower {n:ℕ}(A:Matrix (Fin n) (Fin n) ℂ)(hA:A.IsHermitian)(v:Fin n→ℂ):
    minEig A hA * naturalNorm v ≤ (dotProduct (star v) (A *ᵥ v)).re :=by
  have h:=lower_psd A hA (minEig A hA) (minEig_le A hA)
  have hh:=Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg v)
  have he: (dotProduct (star v) ((A-(minEig A hA:ℂ) • (1:Matrix (Fin n) (Fin n) ℂ))*ᵥv)).re =
      (dotProduct (star v) (A*ᵥv)).re - minEig A hA*naturalNorm v :=by
    rw [Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul]
    simp [naturalNorm,dotProduct]
  rw [he] at hh
  linarith [hh.1]

theorem naturalNorm_eq_norm_sq {n:ℕ}(v:Fin n→ℂ) :
    naturalNorm v = ∑ i,‖v i‖^2:=by
  simp only [naturalNorm,Complex.re_sum,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  apply sum_congr rfl
  intro i _
  rw [Complex.sq_norm]
  unfold Complex.normSq
  change (v i).re * (v i).re - -(v i).im * (v i).im = (v i).re * (v i).re + (v i).im * (v i).im
  ring
def beta2 (n:ℕ):ℝ := minEig (natA n) (natA_hermitian n)

theorem beta2_lower {n:ℕ}(v:Fin n→ℂ):
    beta2 n * naturalNorm v≤ naturalEnergy (-1) v:=by
  rw [natural_energy_neg_one]
  exact minEig_form_lower _ _ _

theorem beta2_attains {n:ℕ}(hn:0< n):
    ∃v:Fin n→ℂ,naturalNorm v=1∧naturalEnergy (-1) v=beta2 n :=by
  obtain ⟨i,hi⟩:=minEig_attains hn (natA n) (natA_hermitian n)
  let v:= (natA_hermitian n).eigenvectorBasis i
  refine ⟨v,?_,?_⟩
  · rw [naturalNorm_eq_norm_sq,←EuclideanSpace.norm_sq_eq]
    rw [(natA_hermitian n).eigenvectorBasis.orthonormal.1 i]
    norm_num
  · rw [natural_energy_neg_one]
    exact ((natA_hermitian n).eigenvalues_eq i).symm.trans hi

#print axioms beta2_lower
#print axioms beta2_attains
end
end Pancake
