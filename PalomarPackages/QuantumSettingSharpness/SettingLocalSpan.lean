module
public import SettingViolation
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
@[expose] public section
namespace SettingSharp
open scoped BigOperators Pointwise
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {I J A : Type}[Fintype I][Fintype J][Fintype A]

abbrev Tight (F : BellForm I J A) := {s : Word I J A // F.detScore s=0}
instance tightFintype (F : BellForm I J A) : Fintype (Tight F) := by classical infer_instance

def tightDet (F : BellForm I J A) (s : Tight F) : Beh I J A Bool :=det s.val.1 s.val.2

/-- A linear functional annihilating the tight words after deleting y
annihilates every deterministic word after deleting y. The missing
setting forces the common normal scalar to vanish. -/
theorem deletion_annihilates (F : BellForm I J A) (N : NormalLaws F) (y : J)
    (L : Beh I (Delete y) A Bool →ₗ[ℝ]ℝ)
    (h : ∀ s : Tight F,L (restrict y (tightDet F s))=0) :
    ∀ a : I→A,∀ b : J→Bool,L (restrict y (det a b))=0 := by
  let G := L.comp (restrict y)
  have hG(s:Word I J A)(hs:F.detScore s=0):(dualForm G).detScore s=0:=by
    rw[←dual_det G s.1 s.2]
    exact h ⟨s,hs⟩
  obtain ⟨k,hk⟩:=normal F (dualForm G) N y hG
  have eval(a:I→A)(b:J→Bool):L (restrict y (det a b))=k*F.detScore (a,b):=by
    change G (det a b)=_
    rw[dual_det]
    exact hk _
  obtain ⟨a,ha⟩:=N.nz y
  let b:J→Bool:=fun _=>false
  have p:=eval a (patch b y true)
  have q:=eval a b
  rw[restrict_patch_ignored] at p
  rw[BellForm.detScore_patch] at p
  have bz:bit (b y)=0:=rfl
  rw[bit_true,bz,sub_zero,one_mul] at p
  have ker:k*(F.ell y).eval a=0:=by linarith
  have hk0:k=0:=(mul_eq_zero.mp ker).resolve_right ha
  intro a b
  rw[eval,hk0,zero_mul]

/-- The exact actual qubit behavior lies in the linear span of the
deleted projections of tight deterministic words. No assumption about
relative interior or full quantum dimensions is used. -/
theorem deletion_qubit_span (F : BellForm I J A) (N : NormalLaws F) (y : J)
    (s t : Word I J A) (r:I→ℝ) (q:J→ℝ) :
    restrict y (qubitBeh s t r q) ∈
      Submodule.span ℝ (Set.range fun z:Tight F=>restrict y (tightDet F z)) := by
  let U:=Submodule.span ℝ (Set.range fun z:Tight F=>restrict y (tightDet F z))
  change restrict y (qubitBeh s t r q)∈U
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).mp
  intro L hL
  have ht : ∀ z:Tight F,L (restrict y (tightDet F z))=0 :=
    fun z=>(Submodule.mem_dualAnnihilator L).mp hL _ (Submodule.subset_span ⟨z,rfl⟩)
  have hz := deletion_annihilates F N y L ht
  have hd (i:I) (j:J) : L (restrict y (pairDelta s t i j))=0:=by
    simp only[pairDelta,map_add,map_sub,hz,zero_add,sub_zero]
  rw[qubit_expand]
  simp only [map_sub,map_add,map_smul,map_sum,smul_eq_mul,hz,hd,mul_zero,zero_add,sub_zero,Finset.sum_const_zero]

theorem deletion_expansion (F : BellForm I J A) (N : NormalLaws F) (y : J)
    (z : Delete y) (x : I) (s t : Word I J A) (r:I→ℝ) (q:J→ℝ) :
    ∃ γ:Tight F→ℝ,(∑ v,γ v)=1 ∧
      ∑ v,γ v•restrict y (tightDet F v)=restrict y (qubitBeh s t r q) := by
  classical
  let f:=fun v:Tight F=>restrict y (tightDet F v)
  have hs:restrict y (qubitBeh s t r q)∈Submodule.span ℝ (Set.range f):=
    deletion_qubit_span F N y s t r q
  obtain ⟨γ,hγ⟩:=(Submodule.mem_span_range_iff_exists_fun ℝ).mp hs
  refine ⟨γ,?_,hγ⟩
  have e:=congrArg (mass (A:=A) (B:=Bool) x z) hγ
  have mq:mass x z (restrict y (qubitBeh s t r q))=1:=by
    change mass x z.val (qubitBeh s t r q)=1
    exact qubit_mass s t r q x z.val
  have m (v:Tight F):mass (A:=A) (B:=Bool) x z (f v)=1:=by
    unfold f tightDet
    rw[restrict_det,mass_det]
  simpa only [map_sum,map_smul,smul_eq_mul,m,mq,mul_one] using e
#print axioms deletion_qubit_span
end
end SettingSharp
