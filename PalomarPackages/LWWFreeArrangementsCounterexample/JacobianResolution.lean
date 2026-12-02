module
public import JacobianBasis
public import Mathlib.RingTheory.Ideal.Span
@[expose] public section
namespace LWWFree
open MvPolynomial Finset Submodule Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K:Type*} [Field K] [CharZero K]

def syzygyHead (chain:Bool)(c:Fin 3→S K):S K :=
  -(∑ i:Fin 3,c i*divideSeven (logCoeff chain i.succ))

theorem syzygy_expand (chain:Bool)(c:Fin 3→S K):
    (∑ i:Fin 3,c i•syzygyVec (K:=K) chain i) =
      ∑ j:Fin 4,(@Fin.cons 3 (fun _=>S K) (syzygyHead chain c) c j) • basisVec (K:=K) chain j := by
  have h2 (a:S K) : @Fin.cons 3 (fun _=>S K) a c 2 = c 1:=rfl
  have h3 (a:S K) : @Fin.cons 3 (fun _=>S K) a c 3 = c 2:=rfl
  funext j
  simp [h2,h3,Fin.sum_univ_three,Fin.sum_univ_four,syzygyVec,syzygyHead,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  ring

theorem syzygy_linearIndependent (chain:Bool):LinearIndependent (S K) (syzygyVec (K:=K) chain) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [syzygy_expand] at hc
  have h := (Fintype.linearIndependent_iff.mp (basis_linearIndependent (K:=K) chain)) _ hc i.succ
  exact h

theorem syzygy_head_eq (chain:Bool)(a:Fin 4→S K)
    (h:(∑ i:Fin 4,a i*logCoeff chain i)=0):
    a 0=syzygyHead chain (fun i=>a i.succ) := by
  rw [Fin.sum_univ_succ,logCoeff_euler] at h
  apply mul_right_cancel₀ (seven_ne_zero (K:=K))
  unfold syzygyHead
  rw [neg_mul,sum_mul]
  have hs : (∑ i:Fin 3,a i.succ*divideSeven (logCoeff chain i.succ)*7) =
      ∑ i:Fin 3,a i.succ*logCoeff chain i.succ := by
    apply sum_congr rfl
    intro i _
    rw [mul_assoc,divideSeven_identity]
  rw [hs]
  linear_combination h

theorem syzygy_span (chain:Bool):span (S K) (Set.range (syzygyVec (K:=K) chain))=(jacobianMap chain).ker := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (LinearMap.mem_ker).2 (syzygy_in_ker chain i)
  · intro z hz
    have hz0 := (LinearMap.mem_ker).1 hz
    have hzlog := ker_to_log chain z hz0
    have hspan:z∈span (S K) (Set.range (basisVec (K:=K) chain)) := by rw [basis_span]; exact hzlog
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun (S K)).1 hspan
    have hmap:=congrArg (jacobianMap (K:=K) chain) ha
    rw [map_sum,hz0] at hmap
    simp_rw [map_smul,jacobian_basis,smul_eq_mul,←mul_assoc] at hmap
    rw [←sum_mul] at hmap
    have hcoeff := (mul_eq_zero.mp hmap).resolve_right (Q_ne_zero chain)
    have hh := syzygy_head_eq chain a hcoeff
    refine (Submodule.mem_span_range_iff_exists_fun (S K)).2 ⟨fun i=>a i.succ,?_⟩
    rw [syzygy_expand,←hh]
    have hcons : Fin.cons (a 0) (fun i=>a i.succ)=a := by
      funext i
      induction i using Fin.cases with
      | zero => rfl
      | succ i => rfl
    rw [hcons]
    exact ha

def jacobianIdeal (chain:Bool):Ideal (S K):=
  Ideal.span (Set.range (fun i:Fin 4=>MvPolynomial.pderiv i (Q chain)))

theorem jacobian_range (chain:Bool):(jacobianMap (K:=K) chain).range=
    (jacobianIdeal (K:=K) chain:Submodule (S K) (S K)) := by
  apply le_antisymm
  · rintro z ⟨a,rfl⟩
    change derive a (Q chain)∈(jacobianIdeal chain)
    unfold derive
    apply sum_mem
    intro i _
    apply Ideal.mul_mem_left
    exact Ideal.subset_span ⟨i,rfl⟩
  · apply span_le.mpr
    rintro z ⟨i,rfl⟩
    refine ⟨Pi.single i 1,?_⟩
    change derive (Pi.single i 1) (Q chain)=_
    unfold derive
    rw [sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp

/-- Exact grading and minimal free-resolution data for the actual Jacobian ideal.
Generators are the four degree-six partial derivatives; the relation module
has a free homogeneous basis of three columns of coefficient degree two. -/
theorem jacobian_resolution (chain:Bool):
    (∀ i:Fin 4,(MvPolynomial.pderiv i (Q (K:=K) chain)).IsHomogeneous 6) ∧
    (jacobianMap (K:=K) chain).range=(jacobianIdeal (K:=K) chain:Submodule (S K) (S K)) ∧
    LinearIndependent (S K) (syzygyVec (K:=K) chain) ∧
    span (S K) (Set.range (syzygyVec (K:=K) chain))=(jacobianMap chain).ker ∧
    (∀ i:Fin 3,∀ j:Fin 4,(syzygyVec (K:=K) chain i j).IsHomogeneous 2) :=
  ⟨fun _=>(Q_homogeneous chain).pderiv,jacobian_range chain,syzygy_linearIndependent chain,syzygy_span chain,syzygy_homogeneous chain⟩

#print axioms jacobian_resolution
end
end LWWFree
