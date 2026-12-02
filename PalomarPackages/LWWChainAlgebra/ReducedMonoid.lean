module
public import StateUnit
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
@[expose] public section
namespace LWWAlgebra
open Finset Submodule MonoidAlgebra Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable (T:Type*) [Fintype T] [CommMonoidWithZero T]

def zeroSymbol : MonoidAlgebra ℚ T:=MonoidAlgebra.single 0 1
def zeroIdeal : Ideal (MonoidAlgebra ℚ T):=Ideal.span {zeroSymbol T}
abbrev Reduced := (MonoidAlgebra ℚ T) ⧸ zeroIdeal T

def reducedBasis (a:{x:T // x≠0}):Reduced T :=
  (Ideal.Quotient.mkₐ ℚ (zeroIdeal T)) (MonoidAlgebra.single a.val 1)

theorem zeroSymbol_zero (r:ℚ) :
    (Ideal.Quotient.mkₐ ℚ (zeroIdeal T)) (MonoidAlgebra.single (0:T) r)=0 := by
  have h : (Ideal.Quotient.mkₐ ℚ (zeroIdeal T)) (zeroSymbol T)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))
  rw [show MonoidAlgebra.single (0:T) r=r•zeroSymbol T from by rw [zeroSymbol,MonoidAlgebra.smul_single,smul_eq_mul,mul_one],
    map_smul,h,smul_zero]

theorem ideal_coeff_nonzero (p:MonoidAlgebra ℚ T)(hp:p∈zeroIdeal T)(a:T)(ha:a≠0):p.coeff a=0 := by
  obtain ⟨q,rfl⟩:=Ideal.mem_span_singleton.1 hp
  rw [zeroSymbol,MonoidAlgebra.coeff_mul,MonoidAlgebra.coeff_single,Finsupp.sum_single_index]
  · simp [zero_mul,Ne.symm ha]
  · simp [zero_mul]

instance nonzeroFintype : Fintype {a:T//a≠0}:=Fintype.ofFinite _

theorem reducedBasis_li : LinearIndependent ℚ (reducedBasis T) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  let p:MonoidAlgebra ℚ T:=∑ x:{a:T//a≠0},MonoidAlgebra.single x.val (g x)
  have hq : (Ideal.Quotient.mkₐ ℚ (zeroIdeal T)) p=0 := by
    unfold p
    rw [map_sum]
    convert hg using 1
    apply sum_congr rfl
    intro x _
    rw [reducedBasis,←map_smul,MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
  have hp:p∈zeroIdeal T:=Ideal.Quotient.eq_zero_iff_mem.1 hq
  have hz:=ideal_coeff_nonzero T p hp a.val a.property
  have hcoeff : p.coeff a.val=g a := by
    unfold p
    rw [MonoidAlgebra.coeff_sum]
    simp_rw [MonoidAlgebra.coeff_single]
    rw [Finset.sum_apply']
    rw [sum_eq_single a]
    · simp
    · intro x _ hx
      simp [Finsupp.single_apply,show x.val≠a.val by intro h; exact hx (Subtype.ext h)]
    · intro h; exact False.elim (h (mem_univ _))
  exact hcoeff.symm.trans hz

theorem reducedBasis_span : span ℚ (Set.range (reducedBasis T))=⊤ := by
  apply le_antisymm le_top
  intro x _
  obtain ⟨p,rfl⟩:=Ideal.Quotient.mkₐ_surjective ℚ (zeroIdeal T) x
  have hsum : p=∑ a:T,MonoidAlgebra.single a (p.coeff a) := by
    rw [←Finsupp.sum_fintype p.coeff MonoidAlgebra.single (fun a=>by simp),MonoidAlgebra.sum_coeff_single]
  rw [hsum,map_sum]
  apply sum_mem
  intro a _
  by_cases ha:a=0
  · subst a; rw [zeroSymbol_zero]; exact zero_mem _
  · have h : (Ideal.Quotient.mkₐ ℚ (zeroIdeal T)) (MonoidAlgebra.single a (p.coeff a)) =
        p.coeff a•reducedBasis T ⟨a,ha⟩ := by
      rw [reducedBasis,←map_smul,MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
    rw [h]
    exact smul_mem _ _ (subset_span ⟨⟨a,ha⟩,rfl⟩)

def actualReducedBasis : Module.Basis {a:T//a≠0} ℚ (Reduced T) :=
  Module.Basis.mk (reducedBasis_li T) (by rw [reducedBasis_span])

theorem reducedBasis_mul (a b:{x:T//x≠0}):
    reducedBasis T a*reducedBasis T b=
      if h:a.val*b.val≠0 then reducedBasis T ⟨a.val*b.val,h⟩ else 0 := by
  rw [reducedBasis,reducedBasis,←map_mul,MonoidAlgebra.single_mul_single,mul_one]
  split
  · rfl
  · rename_i h
    have hz:a.val*b.val=0:=not_not.mp h
    rw [hz,zeroSymbol_zero]

#print axioms actualReducedBasis
#print axioms reducedBasis_mul
end
end LWWAlgebra
