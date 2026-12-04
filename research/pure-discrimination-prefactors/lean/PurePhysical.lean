module
public import PureMeasurement
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic.NoncommRing

@[expose] public section
noncomputable section
namespace PurePrefactor
open scoped BigOperators InnerProductSpace Matrix ComplexOrder
open Finset Matrix Unitary
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

variable {m d:ℕ}

def scaledSignal (ψ:Fin m→Hilbert d)(p:Prior m)(i:Fin m):Hilbert d :=
  (Real.sqrt (p i):ℂ)•ψ i

lemma scaledSignal_gram (ψ:Fin m→Hilbert d)(p:Prior m)(i j:Fin m):
    ⟪scaledSignal ψ p i,scaledSignal ψ p j⟫_ℂ=
      weightedGram (actualGram ψ) p i j := by
  unfold scaledSignal weightedGram actualGram
  rw [inner_smul_left,inner_smul_right]
  simp [Complex.ofReal_mul,mul_assoc]

/-- Actual arbitrary finite-outcome positive measurement matrices. -/
structure PhysicalPOVM (d n:ℕ) where
  effect:Fin n→Matrix (Fin d) (Fin d) ℂ
  positive:∀y,(effect y).PosSemidef
  complete:∑y,effect y=1

/-- Every positive effect has an exact matrix factor. The result is
proved directly from the Hermitian spectral theorem with nonnegative
eigenvalues, not an assumed purification property. -/
theorem positive_factor {E:Matrix (Fin d) (Fin d) ℂ}(h:E.PosSemidef):
    ∃ A:Matrix (Fin d) (Fin d) ℂ,Aᴴ*A=E := by
  let U:Matrix (Fin d) (Fin d) ℂ:=h.isHermitian.eigenvectorUnitary
  let e:Fin d→ℝ:=h.isHermitian.eigenvalues
  let D:Matrix (Fin d) (Fin d) ℂ:=diagonal (fun i=>(Real.sqrt (e i):ℂ))
  have hD:Dᴴ=D:=by
    ext i j
    by_cases he:i=j
    · subst j;simp [D,Matrix.conjTranspose_apply]
    · simp [D,Matrix.conjTranspose_apply,he,Ne.symm he]
  have hDD:D*D=diagonal (fun i=>(e i:ℂ)):=by
    unfold D
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rw [←Complex.ofReal_mul,Real.mul_self_sqrt (h.eigenvalues_nonneg i)]
  refine ⟨D*Uᴴ,?_⟩
  calc
    _=U*(D*D)*Uᴴ:=by
      rw [conjTranspose_mul,conjTranspose_conjTranspose,hD]
      noncomm_ring
    _=U*(diagonal (fun i=>(e i:ℂ)))*Uᴴ:=by rw [hDD]
    _=E:=by
      have hh:=h.isHermitian.spectral_theorem
      rw [conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] at hh
      simpa [U,e,Function.comp_def] using hh.symm

def psdFactor (E:Matrix (Fin d) (Fin d) ℂ)(h:E.PosSemidef):
    Matrix (Fin d) (Fin d) ℂ := Classical.choose (positive_factor h)
lemma psdFactor_gram (E:Matrix (Fin d) (Fin d) ℂ)(h:E.PosSemidef):
    (psdFactor E h)ᴴ*psdFactor E h=E :=
  Classical.choose_spec (positive_factor h)

lemma inner_mulVec_gram {e:ℕ}(A:Matrix (Fin e) (Fin d) ℂ)(u v:Hilbert d):
    ⟪WithLp.toLp 2 (A*ᵥ⇑u),WithLp.toLp 2 (A*ᵥ⇑v)⟫_ℂ=
      (star (⇑u)) ⬝ᵥ ((Aᴴ*A)*ᵥ (⇑v)) := by
  rw [EuclideanSpace.inner_toLp_toLp,dotProduct_comm,star_mulVec,←dotProduct_mulVec,mulVec_mulVec]

def actualOutcome {n:ℕ}(M:PhysicalPOVM d n)(ψ:Fin m→Hilbert d)(p:Prior m)
    (y:Fin n)(i:Fin m):Hilbert d :=
  WithLp.toLp 2 (psdFactor (M.effect y) (M.positive y)*ᵥ (⇑(scaledSignal ψ p i)))

/-- Every actual PSD complete POVM produces the weighted measurement
vectors, with its literal finite Born probabilities. -/
def weightedOfPOVM {n:ℕ}(M:PhysicalPOVM d n)(ψ:Fin m→Hilbert d)(p:Prior m):
    WeightedStep (actualGram ψ) p where
  outcomes:=n
  dimension:=d
  vec:=actualOutcome M ψ p
  gram i j:=by
    unfold actualOutcome
    simp_rw [inner_mulVec_gram,psdFactor_gram]
    rw [←dotProduct_sum,←sum_mulVec,M.complete,one_mulVec]
    rw [dotProduct_comm,←EuclideanSpace.inner_eq_star_dotProduct]
    exact scaledSignal_gram ψ p i j

def actualWeightedBorn {n:ℕ}(M:PhysicalPOVM d n)(ψ:Fin m→Hilbert d)(p:Prior m)
    (y:Fin n)(i:Fin m):ℝ :=
  ((star (⇑(scaledSignal ψ p i))) ⬝ᵥ (M.effect y*ᵥ (⇑(scaledSignal ψ p i)))).re

theorem weightedOfPOVM_born {n:ℕ}(M:PhysicalPOVM d n)(ψ:Fin m→Hilbert d)(p:Prior m)
    (y:Fin n)(i:Fin m):
    posterior (weightedOfPOVM M ψ p) y i=actualWeightedBorn M ψ p y i := by
  unfold posterior weightedOfPOVM actualWeightedBorn actualOutcome
  rw [←psdFactor_gram (M.effect y) (M.positive y),←inner_mulVec_gram]
  change ‖actualOutcome M ψ p y i‖^2=
    (⟪actualOutcome M ψ p y i,actualOutcome M ψ p y i⟫_ℂ).re
  have h:⟪actualOutcome M ψ p y i,actualOutcome M ψ p y i⟫_ℂ=
      ((‖actualOutcome M ψ p y i‖^2:ℝ):ℂ):=by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  have hr:=congrArg Complex.re h
  simpa only [Complex.ofReal_re] using hr.symm

-- Conversely, a Gram factorization is a genuine quantum isometry on
-- the span of the possible prior-scaled states. This proves that any
-- constructed weighted outcome array is physically realizable.
section Isometry
variable {H K:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H]
    [NormedAddCommGroup K][InnerProductSpace ℂ K]

def combination (u:Fin m→H):(Fin m→ℂ)→ₗ[ℂ]H where
  toFun a:=∑i,a i•u i
  map_add' a b:=by simp [add_smul,sum_add_distrib]
  map_smul' c a:=by simp [mul_smul,Finset.smul_sum]

lemma combination_apply (u:Fin m→H)(a:Fin m→ℂ):combination u a=∑i,a i•u i:=rfl
lemma combination_single (u:Fin m→H)(i:Fin m):
    combination u (Pi.single i 1)=u i := by
  classical
  rw [combination_apply]
  rw [sum_eq_single i]
  · simp
  · intro j hj hji;simp [Pi.single_apply,hji]
  · simp

lemma combination_inner (u:Fin m→H)(v:Fin m→K)
    (h:∀ i j,⟪u i,u j⟫_ℂ=⟪v i,v j⟫_ℂ)(a b:Fin m→ℂ):
    ⟪combination u a,combination u b⟫_ℂ=⟪combination v a,combination v b⟫_ℂ := by
  simp_rw [combination_apply,sum_inner,inner_sum,inner_smul_left,inner_smul_right,h]

lemma combination_ker (u:Fin m→H)(v:Fin m→K)
    (h:∀ i j,⟪u i,u j⟫_ℂ=⟪v i,v j⟫_ℂ):
    LinearMap.ker (combination u)≤LinearMap.ker (combination v) := by
  intro a ha
  rw [LinearMap.mem_ker] at *
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  rw [←combination_inner u v h,ha,inner_zero_left]

def spanLinear (u:Fin m→H)(v:Fin m→K)
    (h:∀ i j,⟪u i,u j⟫_ℂ=⟪v i,v j⟫_ℂ):
    LinearMap.range (combination u)→ₗ[ℂ]K :=
  ((LinearMap.ker (combination u)).liftQ (combination v) (combination_ker u v h)).comp
    (combination u).quotKerEquivRange.symm.toLinearMap

lemma spanLinear_apply (u:Fin m→H)(v:Fin m→K)
    (h:∀ i j,⟪u i,u j⟫_ℂ=⟪v i,v j⟫_ℂ)(a:Fin m→ℂ):
    spanLinear u v h ⟨combination u a,⟨a,rfl⟩⟩=combination v a := by
  unfold spanLinear
  rw [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
  have he:=LinearMap.quotKerEquivRange_symm_apply_image (combination u) a ⟨a,rfl⟩
  rw [he]
  rfl

def spanIsometry (u:Fin m→H)(v:Fin m→K)
    (h:∀ i j,⟪u i,u j⟫_ℂ=⟪v i,v j⟫_ℂ):
    LinearMap.range (combination u)→ₗᵢ[ℂ]K :=
  (spanLinear u v h).isometryOfInner (by
    intro x y
    obtain ⟨a,ha⟩:=x.property
    obtain ⟨b,hb⟩:=y.property
    have hx:x=⟨combination u a,⟨a,rfl⟩⟩:=Subtype.ext ha.symm
    have hy:y=⟨combination u b,⟨b,rfl⟩⟩:=Subtype.ext hb.symm
    rw [hx,hy,spanLinear_apply,spanLinear_apply]
    change ⟪combination v a,combination v b⟫_ℂ=⟪combination u a,combination u b⟫_ℂ
    exact (combination_inner u v h a b).symm)

def rangeMember (u:Fin m→H)(i:Fin m):LinearMap.range (combination u):=
  ⟨u i,⟨Pi.single i 1,combination_single u i⟩⟩

lemma spanIsometry_signal (u:Fin m→H)(v:Fin m→K)
    (h:∀ i j,⟪u i,u j⟫_ℂ=⟪v i,v j⟫_ℂ)(i:Fin m):
    spanIsometry u v h (rangeMember u i)=v i := by
  have he:rangeMember u i=⟨combination u (Pi.single i 1),⟨Pi.single i 1,rfl⟩⟩:=
    Subtype.ext (combination_single u i).symm
  rw [he]
  change spanLinear u v h _=_
  rw [spanLinear_apply,combination_single]
end Isometry

def flattenStep {Γ:Gram m}{p:Prior m}(M:WeightedStep Γ p)(i:Fin m):
    EuclideanSpace ℂ (Fin M.outcomes×Fin M.dimension) :=
  WithLp.toLp 2 (fun q=>M.vec q.1 i q.2)

lemma flattenStep_gram {Γ:Gram m}{p:Prior m}(M:WeightedStep Γ p)(i j:Fin m):
    ⟪flattenStep M i,flattenStep M j⟫_ℂ=weightedGram Γ p i j := by
  calc
    _=∑y:Fin M.outcomes,⟪M.vec y i,M.vec y j⟫_ℂ := by
      simp [flattenStep,PiLp.inner_apply,Fintype.sum_prod_type]
    _=_:=M.gram i j

/-- The actual isometry implementing each described measurement: apply
it to a prior-scaled ket in the span of the possible signals, then
measure the first coordinate register, retaining no quantum memory.
The auxiliary register is unconstrained finite dimension. -/
theorem weightedStep_physical (ψ:Fin m→Hilbert d)(p:Prior m)
    (M:WeightedStep (actualGram ψ) p):
    ∃ V:LinearMap.range (combination (scaledSignal ψ p))→ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin M.outcomes×Fin M.dimension),
      ∀i:Fin m,V (rangeMember (scaledSignal ψ p) i)=flattenStep M i := by
  have h(i j:Fin m):⟪scaledSignal ψ p i,scaledSignal ψ p j⟫_ℂ=
      ⟪flattenStep M i,flattenStep M j⟫_ℂ := by rw [scaledSignal_gram,flattenStep_gram]
  exact ⟨spanIsometry (scaledSignal ψ p) (flattenStep M) h,
    spanIsometry_signal _ _ h⟩

#print axioms positive_factor
#print axioms weightedOfPOVM_born
#print axioms weightedStep_physical
end PurePrefactor
end

