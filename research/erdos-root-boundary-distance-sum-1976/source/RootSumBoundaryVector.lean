module
public import RootSumPairIndex
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Erdos1976RootSum
open Finset Set Metric
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000

abbrev StrictPair (n:ℕ) := {e : Fin n×Fin n // e.1<e.2}

/-- Holomorphic vector whose squared Euclidean norm is exactly the
regularized product over all strict index pairs. -/
def boundaryPairVec {n:ℕ}(U:Fin n→Fin n→ℝ)(a:Fin n→ℂ) :
    EuclideanSpace ℂ (Finset (StrictPair n)) :=
  WithLp.toLp 2 (fun J=>
    (∏ e∈J, (a e.val.1-a e.val.2)) *
      ∏ e∈(Finset.univ:Finset (StrictPair n))\J,
          (Real.sqrt (U e.val.1 e.val.2):ℂ))

lemma boundaryPairVec_normSq {n:ℕ}(U:Fin n→Fin n→ℝ)
    (hu:∀i j,i<j→0<U i j)(a:Fin n→ℂ) :
    ‖boundaryPairVec U a‖^2=
      pairProd (fun i j=>‖a i-a j‖^2+U i j) := by
  classical
  rw [EuclideanSpace.norm_sq_eq,pairProd_eq_subtype,Finset.prod_add,Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro J _
  simp only [boundaryPairVec,PiLp.toLp_apply,norm_mul,mul_pow,norm_prod,←Finset.prod_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hu _ _ e.property).le]

lemma boundaryPairVec_update_differentiable {n:ℕ}(U:Fin n→Fin n→ℝ)
    (a:Fin n→ℂ)(i:Fin n) :
    Differentiable ℂ (fun z:ℂ=>boundaryPairVec U (Function.update a i z)) := by
  classical
  apply (differentiable_piLp 2).2
  intro J
  change Differentiable ℂ (fun z:ℂ=>
    (∏ e∈J, (Function.update a i z e.val.1-
      Function.update a i z e.val.2)) *
      ∏ e∈(Finset.univ:Finset (StrictPair n))\J,
        (Real.sqrt (U e.val.1 e.val.2):ℂ))
  apply Differentiable.mul_const
  apply Differentiable.fun_finsetProd
  intro e _
  have h (j:Fin n):Differentiable ℂ (fun z:ℂ=>Function.update a i z j):=by
    by_cases hj:j=i
    · subst j
      rw [show (fun z:ℂ=>Function.update a i z i)=(id:ℂ→ℂ) by
        funext z
        simp only [Function.update_self,id_eq]]
      exact differentiable_id
    · simpa only [Function.update_of_ne hj] using
        (differentiable_const (c:=a j) : Differentiable ℂ (fun _ :ℂ=>a j))
  exact (h e.val.1).sub (h e.val.2)

/-- The singleton-pair component keeps a nonzero linear coefficient in
every coordinate with an incident pair. This gives strict interior
improvement, not merely a weak boundary maximum. -/
lemma boundaryPairVec_update_injective {n:ℕ}(U:Fin n→Fin n→ℝ)
    (hu:∀i j,i<j→0<U i j)(a:Fin n→ℂ){i j:Fin n}(hij:i≠j) :
    Function.Injective (fun z:ℂ=>boundaryPairVec U (Function.update a i z)) := by
  classical
  have hcoef (e:StrictPair n):
      (∏ d∈(Finset.univ:Finset (StrictPair n))\{e},
        (Real.sqrt (U d.val.1 d.val.2):ℂ))≠0:=by
    apply Finset.prod_ne_zero_iff.mpr
    intro d _
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (hu _ _ d.property)).ne'
  intro z w he
  rcases lt_or_gt_of_ne hij with hlt|hgt
  · let e:StrictPair n:=⟨(i,j),hlt⟩
    let c:ℂ:=∏ d∈(Finset.univ:Finset (StrictPair n))\{e},
        (Real.sqrt (U d.val.1 d.val.2):ℂ)
    have h:=congrArg (fun f:EuclideanSpace ℂ (Finset (StrictPair n))=>f {e}) he
    have hlin:(z-a j)*c=(w-a j)*c:=by
      simpa only [boundaryPairVec,PiLp.toLp_apply,Finset.prod_singleton,
        e,Function.update_self,Function.update_of_ne hij.symm,c] using h
    have hc : c ≠ 0 := hcoef e
    have hh : z-a j=w-a j := mul_right_cancel₀ hc hlin
    exact sub_left_inj.mp hh
  · let e:StrictPair n:=⟨(j,i),hgt⟩
    let c:ℂ:=∏ d∈(Finset.univ:Finset (StrictPair n))\{e},
        (Real.sqrt (U d.val.1 d.val.2):ℂ)
    have h:=congrArg (fun f:EuclideanSpace ℂ (Finset (StrictPair n))=>f {e}) he
    have hlin:(a j-z)*c=(a j-w)*c:=by
      simpa only [boundaryPairVec,PiLp.toLp_apply,Finset.prod_singleton,
        e,Function.update_self,Function.update_of_ne hij.symm,c] using h
    have hc : c ≠ 0 := hcoef e
    have hh : a j-z=a j-w := mul_right_cancel₀ hc hlin
    exact sub_right_inj.mp hh

end
end Erdos1976RootSum
