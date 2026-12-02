module
public import ChainBasis
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
@[expose] public section
namespace LWWAlgebra
open Finset Submodule Module Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {E:Type*} [Fintype E] [DecidableEq E] [LinearOrder E]
variable (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)(hG:M.E=Set.univ)(hU:flat M U)
local notation "T" => ChainMonoid M U m odd hG hU
local notation "A" => Reduced T
local notation "St" => State M U m odd
local notation "sym" => stateSymbol M U m odd hG hU

def gradeSubspace (d:Grade m):Submodule ℚ A :=
  span ℚ (Set.range fun a:{a:St//degree M a.val=d}=>sym a.val)

instance gradeFiberFintype (d:Grade m):Fintype {a:St//degree M a.val=d}:=Fintype.ofFinite _

theorem symbol_li : LinearIndependent ℚ sym := by
  have he : (⇑(chainBasis M U m odd hG hU))=sym:=funext (chainBasis_apply M U m odd hG hU)
  rw [←he]
  exact (chainBasis M U m odd hG hU).linearIndependent

theorem symbol_span : span ℚ (Set.range sym)=⊤ := by
  have he : (⇑(chainBasis M U m odd hG hU))=sym:=funext (chainBasis_apply M U m odd hG hU)
  rw [←he]
  exact (chainBasis M U m odd hG hU).span_eq

theorem grade_dim (d:Grade m):
    finrank ℚ (gradeSubspace M U m odd hG hU d)=Fintype.card {a:St//degree M a.val=d} := by
  unfold gradeSubspace
  apply finrank_span_eq_card
  exact (symbol_li M U m odd hG hU).comp Subtype.val Subtype.val_injective

theorem grade_basis_mem (a:St):sym a∈gradeSubspace M U m odd hG hU (degree M a.val) :=
  subset_span ⟨⟨a,rfl⟩,rfl⟩

theorem grade_mul {d e:Grade m}{x y:A}
    (hx:x∈gradeSubspace M U m odd hG hU d)(hy:y∈gradeSubspace M U m odd hG hU e):
    x*y∈gradeSubspace M U m odd hG hU (d+e) := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hx
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hy
  rw [←ha,←hb,sum_mul]
  apply sum_mem
  intro u _
  rw [mul_sum]
  apply sum_mem
  intro v _
  simp only [smul_mul_assoc,mul_smul_comm]
  apply smul_mem
  apply smul_mem
  rw [stateSymbol_mul]
  split
  · rename_i h
    have he:degree M (rawMerge M u.val.val v.val.val)=d+e := by
      rw [degree_merge M U m odd _ _ h,u.property,v.property]
    exact subset_span ⟨⟨⟨rawMerge M u.val.val v.val.val,h.1⟩,he⟩,rfl⟩
  · exact zero_mem _

theorem grade_one : (1:A)∈gradeSubspace M U m odd hG hU 0 := by
  by_cases hu:odd=false∨flat M ∅
  · rw [←stateSymbol_unit M U m odd hG hU hu]
    exact subset_span ⟨⟨⟨unitRaw M U m,unit_valid M U hU m odd hu⟩,degree_unit M U m⟩,rfl⟩
  · rw [chainAlgebra_trivial_of_no_unit M U m odd hG hU hu]
    exact zero_mem _

theorem grade_eq_biSup (d:Grade m): gradeSubspace M U m odd hG hU d =
    ⨆ a:St,⨆ (_ : degree M a.val=d), ℚ ∙ sym a := by
  unfold gradeSubspace
  rw [span_range_eq_iSup]
  rw [iSup_subtype]

theorem grade_iSupIndep : iSupIndep (gradeSubspace M U m odd hG hU) := by
  rw [iSupIndep_def]
  intro d
  have hli := (symbol_li M U m odd hG hU).iSupIndep_span_singleton
  let s:Set St:={a|degree M a.val=d}
  let t:Set St:={a|degree M a.val≠d}
  have hd:Disjoint s t := Set.disjoint_left.mpr (fun a ha hb=>hb ha)
  have hdis:=iSupIndep.disjoint_biSup_biSup hli hd
  rw [grade_eq_biSup]
  apply hdis.mono_right
  apply iSup_le
  intro e
  apply iSup_le
  intro he
  rw [grade_eq_biSup]
  apply iSup_le
  intro a
  apply iSup_le
  intro ha
  exact le_iSup_of_le a (le_iSup_of_le (show a∈t from fun h=>he (ha.symm.trans h)) le_rfl)

theorem grade_iSup_top : (⨆d:Grade m,gradeSubspace M U m odd hG hU d)=⊤ := by
  apply le_antisymm le_top
  rw [←symbol_span M U m odd hG hU]
  apply span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact (le_iSup (gradeSubspace M U m odd hG hU) (degree M a.val))
    (grade_basis_mem M U m odd hG hU a)

theorem grade_internal : DirectSum.IsInternal (gradeSubspace M U m odd hG hU) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (grade_iSupIndep M U m odd hG hU) (grade_iSup_top M U m odd hG hU)

instance actualGradedMonoid : SetLike.GradedMonoid (gradeSubspace M U m odd hG hU) where
  one_mem:=grade_one M U m odd hG hU
  mul_mem:=by intro i j x y hx hy; exact grade_mul M U m odd hG hU hx hy

#print axioms grade_internal
#print axioms grade_dim
#print axioms actualGradedMonoid
end
end LWWAlgebra
