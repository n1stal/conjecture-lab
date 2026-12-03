module
public import VolumeChartMeasure
@[expose] public section
open Finset Matrix MeasureTheory Set
open scoped BigOperators ENNReal ComplexConjugate ComplexOrder
namespace AbsoluteVolume
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxHeartbeats 3000000

def labelPerm{m n:ℕ}(π:Equiv.Perm (Fin (physDim m n))):Equiv.Perm (Fin m×Fin n):=
  (coord m n).trans (π.trans (coord m n).symm)

theorem labelPerm_coord{m n:ℕ}(π:Equiv.Perm (Fin (physDim m n)))(p:Fin m×Fin n):
    coord m n (labelPerm π p)=π (coord m n p):=by simp [labelPerm]

theorem diagState_perm{m n:ℕ}(x:Fin (physDim m n)→ℝ)(π:Equiv.Perm (Fin (physDim m n))):
    diagState (x∘π)=(permMat (labelPerm π))ᴴ*diagState x*permMat (labelPerm π):=by
  unfold diagState
  rw [perm_diag]
  congr 1;funext p
  simp [Function.comp_def,labelPerm_coord]

theorem absSep_perm_forward{m n:ℕ}{x:Fin (physDim m n)→ℝ}(hx:absSep x)
    (π:Equiv.Perm (Fin (physDim m n))):absSep (x∘π):=by
  intro U
  let R:unitary (Phys m n):=permUnitary (labelPerm π)
  let V:unitary (Phys m n):=U*star R
  have h:=hx V
  rw [diagState_perm]
  change PPTBoundary.Separable ((U:Phys m n)*((R:Phys m n)ᴴ*diagState x*(R:Phys m n))*(U:Phys m n)ᴴ)
  change PPTBoundary.Separable (((U:Phys m n)*(R:Phys m n)ᴴ)*diagState x*((U:Phys m n)*(R:Phys m n)ᴴ)ᴴ) at h
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] using h

theorem absPPT_perm_forward{m n:ℕ}{x:Fin (physDim m n)→ℝ}(hx:absPPT x)
    (π:Equiv.Perm (Fin (physDim m n))):absPPT (x∘π):=by
  intro U
  let R:unitary (Phys m n):=permUnitary (labelPerm π)
  let V:unitary (Phys m n):=U*star R
  have h:=hx V
  rw [diagState_perm]
  change (HildebrandPhysical.pt ((U:Phys m n)*((R:Phys m n)ᴴ*diagState x*(R:Phys m n))*(U:Phys m n)ᴴ)).PosSemidef
  change (HildebrandPhysical.pt (((U:Phys m n)*(R:Phys m n)ᴴ)*diagState x*((U:Phys m n)*(R:Phys m n)ᴴ)ᴴ)).PosSemidef at h
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] using h

theorem absSep_perm_iff{m n:ℕ}(x:Fin (physDim m n)→ℝ)(π:Equiv.Perm (Fin (physDim m n))):
    absSep (x∘π)↔absSep x:=by
  refine ⟨fun h=>?_,fun h=> absSep_perm_forward h π⟩
  have hh:=absSep_perm_forward h π.symm
  have e:(x∘π)∘π.symm=x:=by funext i;simp
  rwa [e] at hh

theorem absPPT_perm_iff{m n:ℕ}(x:Fin (physDim m n)→ℝ)(π:Equiv.Perm (Fin (physDim m n))):
    absPPT (x∘π)↔absPPT x:=by
  refine ⟨fun h=>?_,fun h=> absPPT_perm_forward h π⟩
  have hh:=absPPT_perm_forward h π.symm
  have e:(x∘π)∘π.symm=x:=by funext i;simp
  rwa [e] at hh

theorem spectralCAS_perm_iff{D:ℕ}(m:ℕ)(x:Fin D→ℝ)(π:Equiv.Perm (Fin D)):
    spectralCAS m (x∘π)↔spectralCAS m x:=by
  constructor
  · intro h r s
    have e:=h (π.symm r) (π.symm s)
    simpa [Function.comp_def] using e
  · intro h r s
    exact h (π r) (π s)

/-- Linear and constant parts of the literal completion of a trace-one
spectral vector, used for permutation invariance and hyperplane nullity. -/
def completeLinear(D:ℕ):Coords (D-1)→ₗ[ℝ](Fin D→ℝ):=
  LinearMap.pi fun r=> if h:r.val< D-1 then LinearMap.proj ⟨r.val,h⟩ else -∑i:Fin (D-1),LinearMap.proj i
def completeOffset(D:ℕ):Fin D→ℝ:=fun r=> if r.val< D-1 then 0 else 1

theorem complete_affine{D:ℕ}(x:Coords (D-1)):
    completeSpectrum x=completeOffset D+completeLinear D x:=by
  funext r
  by_cases h:r.val< D-1
  · simp [completeSpectrum,completeOffset,completeLinear,h,LinearMap.pi_apply]
  · simp [completeSpectrum,completeOffset,completeLinear,h,LinearMap.pi_apply,slack,sub_eq_add_neg]

theorem complete_continuous(D:ℕ):Continuous (@completeSpectrum D):=by
  have e:(@completeSpectrum D)=fun x=> completeOffset D+completeLinear D x:=funext complete_affine
  rw [e]
  exact continuous_const.add (completeLinear D).continuous_of_finiteDimensional

def permCoords{D:ℕ}(π:Equiv.Perm (Fin D))(x:Coords (D-1)):Coords (D-1):=
  fun i=> completeSpectrum x (π (lowIndex i))
def selectLinear{D:ℕ}(π:Equiv.Perm (Fin D)):(Fin D→ℝ)→ₗ[ℝ]Coords (D-1):=
  LinearMap.pi fun i=> LinearMap.proj (π (lowIndex i))
def permLinear{D:ℕ}(π:Equiv.Perm (Fin D)):Coords (D-1)→ₗ[ℝ]Coords (D-1):=
  (selectLinear π).comp (completeLinear D)
def permOffset{D:ℕ}(π:Equiv.Perm (Fin D)):Coords (D-1):=selectLinear π (completeOffset D)

theorem permCoords_affine{D:ℕ}(π:Equiv.Perm (Fin D))(x:Coords (D-1)):
    permCoords π x=permOffset π+permLinear π x:=by
  change selectLinear π (completeSpectrum x)=selectLinear π _+selectLinear π (completeLinear D x)
  rw [complete_affine,map_add]

theorem complete_perm{D:ℕ}(hD:0< D)(π:Equiv.Perm (Fin D))(x:Coords (D-1)):
    completeSpectrum (permCoords π x)=completeSpectrum x∘π:=by
  apply eq_of_first_and_sum hD
  · intro i
    rw [complete_low]
    rfl
  · rw [complete_sum hD]
    change 1=∑r,completeSpectrum x (π r)
    rw [Fintype.sum_equiv π (fun r=> completeSpectrum x (π r)) (completeSpectrum x) (fun _=> rfl),
      complete_sum hD]

theorem permLinear_inj{D:ℕ}(hD:0< D)(π:Equiv.Perm (Fin D)):Function.Injective (permLinear π):=by
  intro x y h
  have eq:permCoords π x=permCoords π y:=by rw [permCoords_affine,permCoords_affine,h]
  have ee:=congrArg (@completeSpectrum D) eq
  rw [complete_perm hD,complete_perm hD] at ee
  funext i
  have e:=congrFun ee (π.symm (lowIndex i))
  simpa [Function.comp_def,complete_low] using e

theorem permCoords_continuous{D:ℕ}(π:Equiv.Perm (Fin D)):Continuous (permCoords π):=by
  have e:permCoords π=fun x=> permOffset π+permLinear π x:=funext (permCoords_affine π)
  rw [e]
  exact continuous_const.add (permLinear π).continuous_of_finiteDimensional

theorem simplex_complete_nonneg{D:ℕ}(hD:0< D)(x:Coords (D-1)):
    x∈simplex (D-1)↔∀r,0≤ completeSpectrum x r:=by
  constructor
  · intro h r
    unfold completeSpectrum
    split
    · exact h.1 _
    · exact slack_nonneg h
  · intro h
    refine ⟨fun i=>?_ ,?_⟩
    · simpa [complete_low] using h (lowIndex i)
    · have e:=h (finalIndex D hD)
      rw [complete_final] at e
      exact sub_nonneg.mp e

theorem perm_simplex_preimage{D:ℕ}(hD:0< D)(π:Equiv.Perm (Fin D)):
    permCoords π ⁻¹' simplex (D-1)=simplex (D-1):=by
  ext x
  change permCoords π x∈simplex _ ↔ x∈simplex _
  rw [simplex_complete_nonneg hD,simplex_complete_nonneg hD,complete_perm hD]
  constructor
  · intro h r
    have e:=h (π.symm r)
    simpa [Function.comp_def] using e
  · intro h r
    exact h (π r)

/-- Literal permutation of eigenvalues preserves the uniform simplex
Lebesgue measure. The determinant is forced to have absolute value one
because it maps the simplex bijectively onto itself. -/
theorem permCoords_vol_preimage{D:ℕ}(hD:0< D)(π:Equiv.Perm (Fin D))(S:Set (Coords (D-1))):
    volume.real (permCoords π ⁻¹' S)=volume.real S:=by
  have e:permCoords π=fun x=> permOffset π+permLinear π x:=funext (permCoords_affine π)
  have v(T:Set (Coords (D-1))):
      volume.real (permCoords π ⁻¹' T)=|(permLinear π).det⁻¹| *volume.real T:=by
    rw [e];exact affine_preimage_volume _ (permLinear_inj hD π) _ T
  have mass:=v (simplex (D-1))
  rw [perm_simplex_preimage hD] at mass
  change simplexMass (D-1)=|(permLinear π).det⁻¹| *simplexMass (D-1) at mass
  have factor:|(permLinear π).det⁻¹|=1:=by
    have eq:|(permLinear π).det⁻¹| *simplexMass (D-1)=1*simplexMass (D-1):=by rw [one_mul];exact mass.symm
    exact mul_right_cancel₀ (simplexMass_pos (D-1)).ne' eq
  rw [v,factor,one_mul]

#print axioms absSep_perm_iff
#print axioms absPPT_perm_iff
#print axioms permCoords_vol_preimage
end
end AbsoluteVolume
