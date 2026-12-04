module
public import BlochCoordinates

@[expose] public section
namespace C19
noncomputable section
open Matrix Finset Complex MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ComplexOrder ComplexConjugate InnerProductSpace RealInnerProductSpace
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 600000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem born_map_on_density {Y : Type} [MeasurableSpace Y] (M:Op I) (hM:M.PosSemidef)
    (f g:QOp→Y) (hf:Measurable f) (hg:Measurable g)
    (he:∀X:QOp,X.PosSemidef→X.trace=1→f X=g X) :
    (bornLaw M).map f=(bornLaw M).map g := by
  unfold bornLaw
  rw [Measure.map_map hf (conditionalState_measurable M),Measure.map_map hg (conditionalState_measurable M)]
  congr 1
  funext x
  exact he _ (conditionalState_psd M hM x) (conditionalState_trace M hM x)

theorem bornLaw_mass_of_diag (M:Op I) (h:(bornLaw M).map diagonalObs Set.univ=1) :
    bornLaw M Set.univ=1 := by
  rw [Measure.map_apply diagonalObs_measurable MeasurableSet.univ,Set.preimage_univ] at h
  exact h

theorem bornLaw_prob_of_diag (M:Op I) (h:(bornLaw M).map diagonalObs Set.univ=1) :
    IsProbabilityMeasure (bornLaw M) := ⟨bornLaw_mass_of_diag M h⟩

def affineScore (d:Qubit→ℝ) (p:ℝ):ℝ:=d 0*p+d 1*(1-p)
@[fun_prop] theorem affineScore_measurable (d:Qubit→ℝ):Measurable (affineScore d):=by
  unfold affineScore
  fun_prop

theorem born_bloch_projection (M:Op I) (hM:M.PosSemidef) (t:BlochSpace)
    (U:QOp) (hl:Uᴴ*U=1) (hr:U*Uᴴ=1) (d:Qubit→ℝ)
    (h:scoreObs t=U*Matrix.diagonal (fun i=>(d i:ℂ))*Uᴴ) :
    (bornLaw M).map (fun X=>⟪bloch X,t⟫_ℝ)=
      ((bornLaw M).map diagonalObs).map (affineScore d) := by
  have hleft : (Uᴴ)ᴴ*Uᴴ=1 := by simpa only [Matrix.conjTranspose_conjTranspose] using hr
  have hright : Uᴴ*(Uᴴ)ᴴ=1 := by simpa only [Matrix.conjTranspose_conjTranspose] using hl
  have he (X:QOp) (hx:X.PosSemidef) (ht:X.trace=1) :
      ⟪bloch X,t⟫_ℝ = affineScore d (diagonalObs (rotateState Uᴴ X)) := by
    rw [bloch_inner_trace X hx.isHermitian ht,score_trace_rotate X U d t h]
    have hs : (rotateState Uᴴ X).trace=1 := (rotateState_trace _ _ hleft).trans ht
    exact diag_trace_affine _ hs d
  calc
    _ = (bornLaw M).map ((affineScore d ∘ diagonalObs) ∘ rotateState Uᴴ) := by
      apply born_map_on_density M hM
      · fun_prop
      · exact (affineScore_measurable d).comp (diagonalObs_measurable.comp (rotateState_measurable _))
      · exact he
    _ = _ := by
      rw [←Measure.map_map ((affineScore_measurable d).comp diagonalObs_measurable) (rotateState_measurable _),
        born_left Uᴴ hleft hright M,←Measure.map_map (affineScore_measurable d) diagonalObs_measurable]

theorem born_bloch_law_eq (M:Op I) (N:Op J) (hM:M.PosSemidef) (hN:N.PosSemidef)
    [IsFiniteMeasure (bornLaw M)] [IsFiniteMeasure (bornLaw N)]
    (he:(bornLaw M).map diagonalObs=(bornLaw N).map diagonalObs) :
    (bornLaw M).map bloch=(bornLaw N).map bloch := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_map_eq_charFun_map_inner_one bloch_measurable.aemeasurable,
    charFun_map_eq_charFun_map_inner_one bloch_measurable.aemeasurable]
  obtain ⟨U,hl,hr,d,hd⟩:=score_diagonalize t
  rw [born_bloch_projection M hM t U hl hr d hd,born_bloch_projection N hN t U hl hr d hd,he]

theorem born_map_inverse (M:Op I) (hM:M.PosSemidef) :
    ((bornLaw M).map bloch).map fromBloch=bornLaw M := by
  rw [Measure.map_map fromBloch_measurable bloch_measurable]
  calc
    _ = (bornLaw M).map id := by
      apply born_map_on_density M hM
      · exact fromBloch_measurable.comp bloch_measurable
      · exact measurable_id
      · intro X hX ht
        exact fromBloch_bloch X hX.isHermitian ht
    _ = _ := Measure.map_id

/-- Equality of the diagonal marginal suffices here because both physical Born
laws are invariant under every retained-qubit unitary, and supported on actual
trace-one Hermitian matrices. The proof compares all real linear functional
distributions; no replacement of the matrix observation by one scalar. -/
theorem born_full_law_of_diag (M:Op I) (N:Op J) (hM:M.PosSemidef) (hN:N.PosSemidef)
    [IsFiniteMeasure (bornLaw M)] [IsFiniteMeasure (bornLaw N)]
    (he:(bornLaw M).map diagonalObs=(bornLaw N).map diagonalObs) :
    bornLaw M=bornLaw N := by
  have h:=congrArg (Measure.map fromBloch) (born_bloch_law_eq M N hM hN he)
  rw [born_map_inverse M hM,born_map_inverse N hN] at h
  exact h

#print axioms born_bloch_projection
#print axioms born_full_law_of_diag
end
end C19
