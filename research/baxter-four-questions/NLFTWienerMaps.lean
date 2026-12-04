module

public import NLFTWienerCore
public import NLFTDFT
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators Topology
open UniformSpace
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

def finiteCoefL (k:ℤ):Laurent→L[ℂ]ℂ :=
  (show Laurent→ₗ[ℂ]ℂ from {
    toFun := fun p=>coef p k
    map_add' := fun p q=>coef_add p q k
    map_smul' := fun c p=>coef_smul c p k }).mkContinuous 1
      (fun p=>by
        change ‖coef p k‖≤1*‖p‖
        rw [one_mul,norm_laurent]
        exact Wnorm_coeff_le p k)

@[simp] lemma finiteCoefL_apply (k:ℤ)(p:Laurent):finiteCoefL k p=coef p k := rfl

/-- Continuous coefficient acquisition on the completed Laurent algebra. -/
def wcoefL (k:ℤ):Wiener→L[ℂ]ℂ := (finiteCoefL k).fromCompletion

abbrev wcoef (x:Wiener)(k:ℤ):ℂ := wcoefL k x

@[simp] lemma wcoef_emb (p:Laurent)(k:ℤ):wcoef (wEmb p) k=coef p k := by
  change (finiteCoefL k).fromCompletion (wEmb p)=coef p k
  rw [wEmb_coe,ContinuousLinearMap.fromCompletion_apply_coe,finiteCoefL_apply]

@[simp] lemma wcoef_wmono (k j:ℤ)(c:ℂ):
    wcoef (wmono k c) j=if k=j then c else 0 := by simp

@[simp] lemma wcoef_wscalar (k:ℤ)(c:ℂ):
    wcoef (wscalar c) k=if (0:ℤ)=k then c else 0 := by simp [scalar]

@[simp] lemma wcoef_zero (k:ℤ):wcoef 0 k=0 := map_zero _
@[simp] lemma wcoef_one (k:ℤ):wcoef 1 k=if (0:ℤ)=k then 1 else 0 := by
  rw [←wscalar_one,wcoef_wscalar]
@[simp] lemma wcoef_add (x y:Wiener)(k:ℤ):wcoef (x+y) k=wcoef x k+wcoef y k := map_add _ _ _
@[simp] lemma wcoef_sub (x y:Wiener)(k:ℤ):wcoef (x-y) k=wcoef x k-wcoef y k := map_sub _ _ _
@[simp] lemma wcoef_neg (x:Wiener)(k:ℤ):wcoef (-x) k= -wcoef x k := map_neg _ _
@[simp] lemma wcoef_smul (c:ℂ)(x:Wiener)(k:ℤ):wcoef (c • x) k=c*wcoef x k := map_smul _ _ _
@[simp] lemma wcoef_sum {ι:Type*}(S:Finset ι)(f:ι→Wiener)(k:ℤ):
    wcoef (∑ i ∈ S,f i) k=∑ i ∈ S,wcoef (f i) k := map_sum _ _ _
@[simp] lemma wcoef_tsum {ι:Type*}(f:ι→Wiener)(hf:Summable f)(k:ℤ):
    wcoef (∑' i,f i) k=∑' i,wcoef (f i) k := (wcoefL k).map_tsum hf

@[continuity,fun_prop] lemma wcoef_cont (k:ℤ):Continuous (fun x:Wiener=>wcoef x k) :=
  (wcoefL k).continuous

lemma norm_wcoef_le (x:Wiener)(k:ℤ):‖wcoef x k‖≤‖x‖ := by
  refine UniformSpace.Completion.induction_on x ?_ ?_
  · exact isClosed_le (continuous_norm.comp (wcoef_cont k)) continuous_norm
  · intro p
    rw [←wEmb_coe p,wcoef_emb,norm_wEmb]
    exact Wnorm_coeff_le p k

lemma finiteCoef_sum_le (p:Laurent)(S:Finset ℤ):∑ k ∈ S,‖coef p k‖≤Wnorm p := by
  let T:=supp p∪S
  have hS:S⊆T:=Finset.subset_union_right
  have hp:supp p⊆T:=Finset.subset_union_left
  rw [Wnorm_on_superset p T hp]
  exact Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _=>norm_nonneg _)

theorem wcoef_sum_norm_le (x:Wiener)(S:Finset ℤ):∑ k ∈ S,‖wcoef x k‖≤‖x‖ := by
  refine UniformSpace.Completion.induction_on x ?_ ?_
  · exact isClosed_le (continuous_finsetSum S fun k _=>continuous_norm.comp (wcoef_cont k))
      continuous_norm
  · intro p
    rw [←wEmb_coe p,norm_wEmb]
    simp_rw [wcoef_emb]
    exact finiteCoef_sum_le p S

def finiteProjectL (P:ℤ→Prop):Laurent→L[ℂ]Laurent :=
  (show Laurent→ₗ[ℂ]Laurent from {
    toFun := project P
    map_add' := project_add P
    map_smul' := by
      intro c p
      apply laurent_ext
      intro k
      by_cases hk:P k <;> simp [hk] }).mkContinuous 1
        (fun p=>by
          change ‖project P p‖≤1*‖p‖
          rw [one_mul,norm_laurent,norm_laurent]
          exact Wnorm_project P p)

@[simp] lemma finiteProjectL_apply (P:ℤ→Prop)(p:Laurent):finiteProjectL P p=project P p := rfl

/-- Literal frequency projection, extended by its Wiener contraction bound. -/
def wproject (P:ℤ→Prop):Wiener→L[ℂ]Wiener := (finiteProjectL P).completion

@[simp] lemma wproject_emb (P:ℤ→Prop)(p:Laurent):
    wproject P (wEmb p)=wEmb (project P p) := by
  rw [wEmb_coe,wEmb_coe]
  change (finiteProjectL P).completion (p:Wiener)=(project P p:Wiener)
  rw [ContinuousLinearMap.completion_apply_coe,finiteProjectL_apply]

@[continuity,fun_prop] lemma wproject_cont (P:ℤ→Prop):Continuous (wproject P) :=
  (wproject P).continuous

theorem wproject_norm_le (P:ℤ→Prop)(x:Wiener):‖wproject P x‖≤‖x‖ := by
  refine UniformSpace.Completion.induction_on x ?_ ?_
  · exact isClosed_le (continuous_norm.comp (wproject_cont P)) continuous_norm
  · intro p
    rw [←wEmb_coe p,wproject_emb,norm_wEmb,norm_wEmb]
    exact Wnorm_project P p

@[simp] theorem wcoef_project (P:ℤ→Prop)(x:Wiener)(k:ℤ):
    wcoef (wproject P x) k=if P k then wcoef x k else 0 := by
  by_cases hk:P k
  · rw [ite_eq_left hk]
    refine UniformSpace.Completion.induction_on x ?_ ?_
    · exact isClosed_eq ((wcoef_cont k).comp (wproject_cont P)) (wcoef_cont k)
    · intro p
      rw [←wEmb_coe p]
      simp [hk]
  · rw [ite_eq_right hk]
    refine UniformSpace.Completion.induction_on x ?_ ?_
    · exact isClosed_eq ((wcoef_cont k).comp (wproject_cont P)) continuous_const
    · intro p
      rw [←wEmb_coe p]
      simp [hk]

def finiteReflectAdd : Laurent→+Laurent where
  toFun := reflect
  map_zero' := reflect_zero
  map_add' := reflect_add

lemma finiteReflect_cont : Continuous finiteReflectAdd := by
  apply AddMonoidHomClass.continuous_of_bound finiteReflectAdd 1
  intro p
  change ‖reflect p‖≤1*‖p‖
  rw [one_mul,norm_laurent,norm_laurent]
  exact Wnorm_reflect_le p

/-- The genuine conjugate-frequency reflection is an additive isometry. -/
def wreflect : Wiener→+Wiener := finiteReflectAdd.completion finiteReflect_cont

@[simp] lemma wreflect_emb (p:Laurent):wreflect (wEmb p)=wEmb (reflect p) :=
  finiteReflectAdd.completion_coe finiteReflect_cont p

@[continuity,fun_prop] lemma wreflect_cont : Continuous wreflect :=
  finiteReflectAdd.continuous_completion finiteReflect_cont

@[simp] lemma wreflect_zero : wreflect 0=0 := map_zero _
@[simp] lemma wreflect_add (x y:Wiener):wreflect (x+y)=wreflect x+wreflect y := map_add _ _ _
@[simp] lemma wreflect_sub (x y:Wiener):wreflect (x-y)=wreflect x-wreflect y := map_sub _ _ _
@[simp] lemma wreflect_neg (x:Wiener):wreflect (-x)= -wreflect x := map_neg _ _

@[simp] theorem wnorm_reflect (x:Wiener):‖wreflect x‖=‖x‖ := by
  refine UniformSpace.Completion.induction_on x ?_ ?_
  · exact isClosed_eq (continuous_norm.comp wreflect_cont) continuous_norm
  · intro p
    rw [←wEmb_coe p,wreflect_emb,norm_wEmb,norm_wEmb]
    exact Wnorm_reflect p

@[simp] theorem wreflect_involutive (x:Wiener):wreflect (wreflect x)=x := by
  refine UniformSpace.Completion.induction_on x ?_ ?_
  · exact isClosed_eq (wreflect_cont.comp wreflect_cont) continuous_id
  · intro p
    rw [←wEmb_coe p]
    simp

@[simp] theorem wreflect_one : wreflect 1=1 := by
  have h:=wreflect_emb (1:Laurent)
  rw [reflect_one,map_one] at h
  exact h

@[simp] theorem wreflect_mul (x y:Wiener):wreflect (x*y)=wreflect x*wreflect y := by
  refine UniformSpace.Completion.induction_on₂ x y ?_ ?_
  · exact isClosed_eq (wreflect_cont.comp (continuous_fst.mul continuous_snd))
      ((wreflect_cont.comp continuous_fst).mul (wreflect_cont.comp continuous_snd))
  · intro p q
    rw [←wEmb_coe p,←wEmb_coe q]
    rw [←map_mul wEmb p q,wreflect_emb,reflect_mul,map_mul wEmb,wreflect_emb,wreflect_emb]

@[simp] theorem wcoef_reflect (x:Wiener)(k:ℤ):wcoef (wreflect x) k=star (wcoef x (-k)) := by
  refine UniformSpace.Completion.induction_on x ?_ ?_
  · exact isClosed_eq ((wcoef_cont k).comp wreflect_cont)
      (continuous_star.comp (wcoef_cont (-k)))
  · intro p
    rw [←wEmb_coe p]
    simp

@[simp] theorem wreflect_scalar (c:ℂ):wreflect (wscalar c)=wscalar (star c) := by simp

@[simp] theorem wreflect_smul (c:ℂ)(x:Wiener):wreflect (c • x)=star c • wreflect x := by
  rw [wscalar_smul,wreflect_mul,wreflect_scalar,wscalar_smul]

lemma finiteEval_cont (z:ℂ)(hz:‖z‖=1):
    Continuous (evalHom z (norm_one_ne_zero hz)) := by
  apply AddMonoidHomClass.continuous_of_bound
    (evalHom z (norm_one_ne_zero hz)).toAddMonoidHom 1
  intro p
  change ‖evalL p z (norm_one_ne_zero hz)‖≤1*‖p‖
  rw [one_mul,norm_laurent]
  exact eval_norm_le p z hz

/-- The evaluation homomorphism is actual circle evaluation of convolution. -/
def wevalHom (z:ℂ)(hz:‖z‖=1):Wiener→+*ℂ :=
  UniformSpace.Completion.extensionHom (evalHom z (norm_one_ne_zero hz)) (finiteEval_cont z hz)

abbrev weval (x:Wiener)(z:ℂ)(hz:‖z‖=1):ℂ := wevalHom z hz x

@[simp] lemma weval_emb (p:Laurent)(z:ℂ)(hz:‖z‖=1):
    weval (wEmb p) z hz=evalL p z (norm_one_ne_zero hz) :=
  UniformSpace.Completion.extensionHom_coe _ _ p

@[continuity,fun_prop] lemma weval_cont (z:ℂ)(hz:‖z‖=1):
    Continuous (fun x:Wiener=>weval x z hz) :=
  UniformSpace.Completion.continuous_extension

@[simp] lemma weval_zero (z:ℂ)(hz:‖z‖=1):weval 0 z hz=0 := map_zero _
@[simp] lemma weval_one (z:ℂ)(hz:‖z‖=1):weval 1 z hz=1 := map_one _
@[simp] lemma weval_add (x y:Wiener)(z:ℂ)(hz:‖z‖=1):
    weval (x+y) z hz=weval x z hz+weval y z hz := map_add _ _ _
@[simp] lemma weval_sub (x y:Wiener)(z:ℂ)(hz:‖z‖=1):
    weval (x-y) z hz=weval x z hz-weval y z hz := map_sub _ _ _
@[simp] lemma weval_mul (x y:Wiener)(z:ℂ)(hz:‖z‖=1):
    weval (x*y) z hz=weval x z hz*weval y z hz := map_mul _ _ _
@[simp] lemma weval_neg (x:Wiener)(z:ℂ)(hz:‖z‖=1):
    weval (-x) z hz= -weval x z hz := map_neg _ _
@[simp] lemma weval_mono (k:ℤ)(c z:ℂ)(hz:‖z‖=1):
    weval (wmono k c) z hz=c*z^k := by simp
@[simp] lemma weval_scalar (c z:ℂ)(hz:‖z‖=1):weval (wscalar c) z hz=c := by simp [scalar]
@[simp] lemma weval_smul (c:ℂ)(x:Wiener)(z:ℂ)(hz:‖z‖=1):
    weval (c • x) z hz=c*weval x z hz := by rw [wscalar_smul,weval_mul,weval_scalar]

def wevalL (z:ℂ)(hz:‖z‖=1):Wiener→L[ℂ]ℂ where
  toFun := fun x=>weval x z hz
  map_add' := fun x y=>weval_add x y z hz
  map_smul' := fun c x=>weval_smul c x z hz
  cont := weval_cont z hz

@[simp] lemma wevalL_apply (z:ℂ)(hz:‖z‖=1)(x:Wiener):
    wevalL z hz x=weval x z hz := rfl

@[simp] lemma weval_tsum {ι:Type*}(f:ι→Wiener)(hf:Summable f)(z:ℂ)(hz:‖z‖=1):
    weval (∑' i,f i) z hz=∑' i,weval (f i) z hz := (wevalL z hz).map_tsum hf

theorem weval_norm_le (x:Wiener)(z:ℂ)(hz:‖z‖=1):‖weval x z hz‖≤‖x‖ := by
  refine UniformSpace.Completion.induction_on x ?_ ?_
  · exact isClosed_le (continuous_norm.comp (weval_cont z hz)) continuous_norm
  · intro p
    rw [←wEmb_coe p,weval_emb,norm_wEmb]
    exact eval_norm_le p z hz

@[simp] theorem weval_reflect (x:Wiener)(z:ℂ)(hz:‖z‖=1):
    weval (wreflect x) z hz=star (weval x z hz) := by
  refine UniformSpace.Completion.induction_on x ?_ ?_
  · exact isClosed_eq ((weval_cont z hz).comp wreflect_cont)
      (continuous_star.comp (weval_cont z hz))
  · intro p
    rw [←wEmb_coe p,wreflect_emb,weval_emb,weval_emb]
    exact eval_reflect p z hz

#print axioms wcoef_sum_norm_le
#print axioms wcoef_project
#print axioms wreflect_mul
#print axioms weval_reflect
end BaxterNLFT
end
