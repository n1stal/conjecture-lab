module

public import NLFTLaurent
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Group.Uniform

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
open UniformSpace
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

@[simp] lemma coef_smul (c:ℂ)(p:Laurent)(k:ℤ):
    coef (c • p) k=c*coef p k := rfl

lemma scalar_smul_eq_mul (c:ℂ)(p:Laurent):c • p=scalar c*p := by
  ext k
  simp

lemma Wnorm_smul (c:ℂ)(p:Laurent):Wnorm (c • p)=‖c‖*Wnorm p := by
  by_cases hc:c=0
  · simp [hc]
  · have hs:supp (c • p)=supp p := by
      ext k
      simp [hc]
    unfold Wnorm
    rw [hs,Finset.mul_sum]
    simp_rw [coef_smul,norm_mul]

lemma Wnorm_eq_zero (p:Laurent):Wnorm p=0↔p=0 := by
  constructor
  · intro h
    ext k
    have hk:=Wnorm_coeff_le p k
    rw [h] at hk
    have hz:‖coef p k‖=0:=le_antisymm hk (norm_nonneg _)
    simpa only [coef_zero,norm_eq_zero] using hz
  · rintro rfl
    exact Wnorm_zero

/-- The finite convolution algebra itself carries the actual Wiener norm. -/
instance laurentNorm : Norm Laurent := ⟨Wnorm⟩

@[simp] lemma norm_laurent (p:Laurent):‖p‖=Wnorm p := rfl

theorem laurentNormCore : NormedSpace.Core ℂ Laurent where
  norm_nonneg := Wnorm_nonneg
  norm_smul := Wnorm_smul
  norm_triangle := Wnorm_add
  norm_eq_zero_iff := Wnorm_eq_zero

instance laurentNormedAddCommGroup : NormedAddCommGroup Laurent :=
  NormedAddCommGroup.ofCore laurentNormCore

instance laurentNormedRing : NormedRing Laurent where
  __ : NormedAddCommGroup Laurent := laurentNormedAddCommGroup
  __ : Ring Laurent := inferInstance
  norm_mul_le := Wnorm_mul

instance laurentNormedCommRing : NormedCommRing Laurent where
  __ : NormedRing Laurent := laurentNormedRing
  __ : CommRing Laurent := inferInstance

instance laurentNormOne : NormOneClass Laurent := ⟨Wnorm_one⟩

instance laurentNormedAlgebra : NormedAlgebra ℂ Laurent where
  __ : Algebra ℂ Laurent := inferInstance
  norm_smul_le c p := le_of_eq (Wnorm_smul c p)

/-- The Banach completion of exactly the finite Laurent convolution ring. -/
abbrev Wiener := UniformSpace.Completion Laurent

abbrev wEmb : Laurent→+*Wiener := UniformSpace.Completion.coeRingHom

lemma wEmb_coe (p:Laurent):wEmb p=(p:Wiener) := rfl

abbrev wmono (k:ℤ)(c:ℂ):Wiener := wEmb (mono k c)
abbrev wscalar (c:ℂ):Wiener := wEmb (scalar c)

@[simp] lemma norm_wEmb (p:Laurent):‖wEmb p‖=Wnorm p :=
  UniformSpace.Completion.norm_coe p

@[simp] lemma norm_wmono (k:ℤ)(c:ℂ):‖wmono k c‖=‖c‖ := by
  rw [norm_wEmb,Wnorm_mono]

@[simp] lemma norm_wscalar (c:ℂ):‖wscalar c‖=‖c‖ := norm_wmono _ _

@[simp] lemma wscalar_one : wscalar 1=1 := by
  change wEmb (scalar 1)=1
  rw [scalar_one,map_one]

@[simp] lemma wscalar_zero : wscalar 0=0 := by
  change wEmb (scalar 0)=0
  rw [scalar_zero,map_zero]

instance wienerNormOne : NormOneClass Wiener where
  norm_one := by rw [←wscalar_one,norm_wscalar,norm_one]

@[simp] lemma wEmb_smul (c:ℂ)(p:Laurent):wEmb (c • p)=c • wEmb p := by
  change ((c • p:Laurent):Wiener)=c • (p:Wiener)
  exact UniformSpace.Completion.coe_smul c p

lemma wscalar_smul (c:ℂ)(x:Wiener):c • x=wscalar c*x := by
  refine UniformSpace.Completion.induction_on x ?_ ?_
  · exact isClosed_eq (continuous_const_smul c) (continuous_const.mul continuous_id)
  · intro p
    change c • wEmb p=wEmb (scalar c)*wEmb p
    rw [←wEmb_smul,←map_mul,scalar_smul_eq_mul]

@[simp] lemma wAlgebraMap_eq (c:ℂ):algebraMap ℂ Wiener c=wscalar c := by
  rw [Algebra.algebraMap_eq_smul_one,wscalar_smul,mul_one]

lemma exists_wEmb_near (x:Wiener){ε:ℝ}(he:0<ε):
    ∃ p:Laurent,‖x-wEmb p‖<ε := by
  obtain ⟨p,hp⟩:=UniformSpace.Completion.denseRange_coe.exists_dist_lt x he
  refine ⟨p,?_⟩
  rw [wEmb_coe]
  simpa only [dist_eq_norm] using hp

lemma wiener_le_of_all_near {a b:ℝ}(h:∀ ε>0,a≤b+ε):a≤b := by
  by_contra h'
  have he:0<(a-b)/2:=by linarith
  linarith [h ((a-b)/2) he]

#print axioms laurentNormCore
#print axioms norm_wEmb
#print axioms exists_wEmb_near
end BaxterNLFT
end
