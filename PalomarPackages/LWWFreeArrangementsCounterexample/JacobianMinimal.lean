module
public import JacobianResolution
@[expose] public section
namespace LWWFree
open MvPolynomial Finset Submodule Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {K:Type*} [Field K] [CharZero K]

theorem homogeneous_const_zero (p:S K)(n:ℕ)(hn:n≠0)(h:p.IsHomogeneous n):
    p.constantCoeff=0 := by
  rw [MvPolynomial.constantCoeff_eq]
  apply h.coeff_eq_zero
  simpa using Ne.symm hn

theorem syzygy_constant_zero (chain:Bool)(i:Fin 3)(j:Fin 4):
    (syzygyVec (K:=K) chain i j).constantCoeff=0 :=
  homogeneous_const_zero _ _ (by decide) (syzygy_homogeneous chain i j)

theorem all_relations_constant_zero (chain:Bool)(z:Vectors K)
    (hz:jacobianMap chain z=0):∀ j:Fin 4,(z j).constantCoeff=0 := by
  have hm:z∈span (S K) (Set.range (syzygyVec (K:=K) chain)) := by
    rw [syzygy_span]
    exact (LinearMap.mem_ker).2 hz
  obtain ⟨a,ha⟩:∃ a:Fin 3→S K,∑ i,a i•syzygyVec (K:=K) chain i=z :=
    (Submodule.mem_span_range_iff_exists_fun (S K)).1 hm
  intro j
  have he := congrFun ha j
  have hs : (∑ i:Fin 3,a i•syzygyVec (K:=K) chain i) j =
      ∑ i:Fin 3,a i*syzygyVec (K:=K) chain i j :=
    Finset.sum_apply j univ (fun i=>a i•syzygyVec (K:=K) chain i)
  rw [hs] at he
  rw [←he,map_sum]
  simp [map_mul,syzygy_constant_zero]

#print axioms all_relations_constant_zero
end
end LWWFree
