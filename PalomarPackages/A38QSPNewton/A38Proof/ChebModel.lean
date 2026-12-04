module
public import A38Proof.PolyModel
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
open Polynomial
open scoped BigOperators
namespace A38
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section

def chebBasis : Module.Basis ℕ ℝ ℝ[X] :=
  (Polynomial.Chebyshev.chebyshevTSequence ℝ).basis
    (fun i => isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.Chebyshev.T_ne_zero ℝ i)))

@[simp] theorem chebBasis_eq (i:ℕ) : chebBasis i=Polynomial.Chebyshev.T ℝ i := by
  simp [chebBasis,Polynomial.Chebyshev.chebyshevTSequence]

theorem cheb_repr_support (p:ℝ[X]) (m:ℕ) (hp:p.natDegree≤m) :
    (chebBasis.repr p).support ⊆ Finset.range (m+1) := by
  have hmem : p ∈ Polynomial.degreeLE ℝ m := by
    rw [Polynomial.mem_degreeLE]
    exact degree_le_of_natDegree_le hp
  have hspan : p ∈ Submodule.span ℝ (chebBasis '' Set.Iic m) := by
    have hs := (Polynomial.Chebyshev.chebyshevTSequence ℝ).span_degreeLE
      (m:=m) (fun i _ => isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.Chebyshev.T_ne_zero ℝ i)))
    rw [← hs] at hmem
    simpa only [chebBasis_eq, Polynomial.Chebyshev.chebyshevTSequence, Polynomial.Sequence.elems', Polynomial.Sequence.coeFun] using hmem
  have hsub := chebBasis.repr_support_subset_of_mem_span (Set.Iic m) hspan
  intro j hj
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hsub hj))

theorem cheb_expansion (p:ℝ[X]) (m:ℕ) (hp:p.natDegree≤m) :
    (∑ j:Fin (m+1), (chebBasis.repr p j.val) • Polynomial.Chebyshev.T ℝ (j.val:ℤ))=p := by
  have h:=chebBasis.linearCombination_repr p
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at h
  simp_rw [← chebBasis_eq]
  calc
    (∑ j:Fin (m+1), (chebBasis.repr p j.val) • chebBasis j.val)
        = ∑ j ∈ Finset.range (m+1), chebBasis.repr p j • chebBasis j :=
          Fin.sum_univ_eq_sum_range (fun j=>chebBasis.repr p j • chebBasis j) _
    _ = ∑ j ∈ (chebBasis.repr p).support, chebBasis.repr p j • chebBasis j := by
      symm
      apply Finset.sum_subset (cheb_repr_support p m hp)
      intro j _ hj
      simp [Finsupp.notMem_support_iff.mp hj]
    _ = p := h

theorem eval_finset_sum {ι:Type*} (s:Finset ι) (f:ι→ℝ[X]) (x:ℝ) :
    (∑ i ∈ s,f i).eval x=∑ i ∈ s,(f i).eval x := by
  exact map_sum (Polynomial.evalRingHom x) f s

theorem eval_real_smul (a x:ℝ) (p:ℝ[X]) : (a • p).eval x=a*p.eval x := by
  rw [Polynomial.smul_eq_C_mul,eval_C_mul]

def extend {m:ℕ} (φ:Fin (m+1)→ℝ) (j:ℕ) : ℝ :=
  if h:j<m+1 then φ ⟨j,h⟩ else 0

@[simp] theorem extend_val {m:ℕ} (φ:Fin (m+1)→ℝ) (j:Fin (m+1)) :
    extend φ j.val=φ j := by simp [extend,j.isLt]

@[simp] theorem extend_zero (m:ℕ) : extend (0:Fin (m+1)→ℝ)=fun _=>0 := by
  funext j; simp [extend]

/-- Actual Chebyshev coefficients of the palindromic physical response, in the exact order of (9)–(11) of Dong–Lin–Ni–Wang. -/
def coeffMap (m:ℕ) (φ:Fin (m+1)→ℝ) : Fin (m+1)→ℝ :=
  fun j => chebBasis.repr (pstate m (extend φ)).b j.val

def synth (m:ℕ) (c:Fin (m+1)→ℝ) (θ:ℝ) : ℝ :=
  ∑ j, c j*Real.cos (2*(j.val:ℝ)*θ)

theorem coeffMap_response (m:ℕ) (φ:Fin (m+1)→ℝ) (θ:ℝ) :
    synth m (coeffMap m φ) θ=response m θ (extend φ) := by
  rw [response_poly]
  have he:=congrArg (fun p:ℝ[X]=>p.eval (Real.cos (2*θ)))
      (cheb_expansion _ m (poly_degree m (extend φ)).2.1)
  rw [← he]
  simp only [synth,coeffMap,eval_finset_sum,eval_real_smul,Polynomial.Chebyshev.T_real_cos,Int.cast_natCast,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  ring

def targetPoly (m:ℕ) (c:Fin (m+1)→ℝ) : ℝ[X] :=
  ∑ j, c j • Polynomial.Chebyshev.T ℝ (2*(j.val:ℤ))

theorem targetPoly_eval_cos (m:ℕ) (c:Fin (m+1)→ℝ) (θ:ℝ) :
    (targetPoly m c).eval (Real.cos θ)=synth m c θ := by
  simp only [targetPoly,synth,eval_finset_sum,eval_real_smul,smul_eq_mul,
    Polynomial.Chebyshev.T_real_cos,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]

/-- Uniqueness of the finite Chebyshev expansion from all physical signal points. -/
theorem synth_injective (m:ℕ) (a b:Fin (m+1)→ℝ)
    (h:∀θ, synth m a θ=synth m b θ) : a=b := by
  let p:ℝ[X] := ∑ j:Fin (m+1), (a j-b j) • chebBasis j.val
  have hp : ∀ x∈Set.Icc (-1:ℝ) 1, p.eval x=0 := by
    intro x hx
    let θ := Real.arccos x/2
    have hc:Real.cos (2*θ)=x := by
      rw [show 2*θ=Real.arccos x by dsimp [θ]; ring]
      exact Real.cos_arccos hx.1 hx.2
    rw [←hc]
    simp only [p,eval_finset_sum,eval_real_smul,smul_eq_mul,chebBasis_eq,
      Polynomial.Chebyshev.T_real_cos,Int.cast_natCast]
    convert sub_eq_zero.mpr (h θ) using 1
    rw [synth,synth,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [show (j.val:ℝ)*(2*θ)=2*(j.val:ℝ)*θ by ring]
    ring
  have hp0 : p=0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Icc_infinite (by norm_num : (-1:ℝ)<1)).mono
    intro x hx
    show p.eval x=(0:ℝ[X]).eval x
    simp [hp x hx]
  funext j
  have hr:=congrArg (chebBasis.coord j.val) hp0
  simp only [p,map_sum,map_smul,map_zero,Module.Basis.coord_apply,
    Module.Basis.repr_self_apply] at hr
  have hsum : (∑ i:Fin (m+1), (a i-b i) • (if i.val=j.val then (1:ℝ) else 0))=a j-b j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hv:i.val≠j.val:=fun he=>hij (Fin.ext he)
      simp [hv]
    · intro hj; exact False.elim (hj (Finset.mem_univ _))
  rw [hsum] at hr
  exact sub_eq_zero.mp hr

#print axioms coeffMap_response
#print axioms synth_injective
end
end A38
