module
public import RealRepresentation
@[expose] public section
namespace LWWReal
open Finset Submodule Module Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

variable {E W:Type*} [Fintype E] [DecidableEq E]
variable [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W]

abbrev RealArrangement (v:E→W) := Module.Dual ℝ (Core (F:=ℝ) v)

def forms (v:E→W)(e:E):RealArrangement v→ₗ[ℝ]ℝ :=
  { toFun := fun x=>x (coreVec (F:=ℝ) v e)
    map_add' := by intro x y; rfl
    map_smul' := by intro a x; rfl }

-- Point evaluation on a vector defines the corresponding linear form.
theorem forms_apply (v:E→W)(e:E)(x:RealArrangement v):forms v e x=x (coreVec (F:=ℝ) v e) := rfl

theorem zeroSpace_annihilator (v:E→W)(A:Finset E) :
    zeroSpace (forms v) ⊤ A = (span ℝ (coreVec (F:=ℝ) v '' (A:Set E))).dualAnnihilator := by
  ext x
  rw [mem_zeroSpace,Submodule.mem_dualAnnihilator]
  simp only [mem_top,true_and,forms_apply]
  constructor
  · intro hh y hy
    have hle : span ℝ (coreVec (F:=ℝ) v '' (A:Set E))≤LinearMap.ker x := by
      apply span_le.mpr
      rintro _ ⟨e,he,rfl⟩
      exact hh e he
    exact hle hy
  · intro hh e he
    exact hh _ (subset_span ⟨e,he,rfl⟩)

theorem zeroSpace_rank (M:Matroid E)(v:E→W)(h:Represents (F:=ℝ) M v)(A:Finset E) :
    finrank ℝ (zeroSpace (forms v) ⊤ A)=(M.eRk Set.univ).toNat-(M.eRk (A:Set E)).toNat := by
  let U := span ℝ (coreVec (F:=ℝ) v '' (A:Set E))
  have hd : finrank ℝ U.dualAnnihilator=(M.eRk Set.univ).toNat-(M.eRk (A:Set E)).toNat := by
    have hh := Subspace.finrank_add_finrank_dualAnnihilator_eq U
    have hU : finrank ℝ U=(M.eRk (A:Set E)).toNat:=core_subset_rank M v h _
    rw [hU,core_finrank M v h] at hh
    omega
  exact (congrArg (fun Z:Submodule ℝ (RealArrangement v)=>finrank ℝ ↥Z) (zeroSpace_annihilator v A)).trans hd

theorem weight_rank (M:Matroid E)(v:E→W)(h:Represents (F:=ℝ) M v)(A:Finset E) :
    weight (forms v) ⊤ A=(-1:ℤ)^((M.eRk Set.univ).toNat-(M.eRk (A:Set E)).toNat) := by
  unfold weight; rw [zeroSpace_rank M v h A]

def realChainEvaluation (M:Matroid E)(k:ℕ):ℤ :=
  ∑ C:ChainsWithin (univ:Finset E) k,(-1:ℤ)^(∑ i:Fin k,(C.val i).card)*
    ∏i:Fin k,(-1:ℤ)^((M.eRk Set.univ).toNat-(M.eRk (C.val i:Set E)).toNat)

theorem realChain_eq (M:Matroid E)(v:E→W)(h:Represents (F:=ℝ) M v)(k:ℕ) :
    realChainEvaluation M k=chainEval (weight (forms v) ⊤) univ k := by
  rw [←literalChain_eq]
  unfold realChainEvaluation literalChain
  simp_rw [weight_rank M v h]

theorem lazzaro_wakefield_weiss_problem_4_1
    (M:Matroid E)(v:E→W)(h:Represents (F:=ℝ) M v)(k:ℕ) :
    realChainEvaluation M k=(-1:ℤ)^(k*(M.eRk Set.univ).toNat)*(towerCount (forms v) ⊤ univ k:ℤ) := by
  rw [realChain_eq M v h,chainEval_tower]
  have hd : finrank ℝ ↥(⊤:Submodule ℝ (RealArrangement v))=(M.eRk Set.univ).toNat := by
    rw [finrank_top,Subspace.dual_finrank_eq,core_finrank M v h]
  rw [hd]

#print axioms lazzaro_wakefield_weiss_problem_4_1
end
end LWWReal
