module
public import EhrhartMoment
public import FaceJetSplit

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical Polynomial
variable {k:Nat}

noncomputable def hMass (H:ℤ[X]) : ℚ :=
  ∑ i∈H.support,(H.coeff i:ℚ)

/-- Actual Batyrev–Schaller weighted variance identity for the count
numerator of any finite integral reflexive H/V polytope with
irredundant support normals. The fan, exact Ehrhart rational identity,
rank-two local correction, lattice volume and ridge measures were
derived in Lean, not included as assumptions. -/
theorem ehrhart_weighted_variance_identity (P:ReflexiveHV (Dim k))
    {H:ℤ[X]} (hH:IsEhrhartNumerator P H)
    (hstrict:∀ u∈P.normals,FacetStrict P u) :
    (hMass H:ℝ)=((k+2).factorial:ℝ)*(volume (bodyFin P)).toReal ∧
    (centeredSecondMoment H (k+2):ℝ)=
      (k+2:ℝ)*(hMass H:ℝ)/12+
      (∑ p∈adjacentPairs P,(dualLength p.1 p.2:ℝ)*ridgeNormVolume P p.1 p.2)/12 := by
  obtain ⟨G,hunit,hG⟩:=P.exists_smooth_radial_refinement
  let F:=smoothMatrixFanToFan G hunit
  have hjet:=ehrhartNumerator_actualFanJet P hH G hG hunit
  have hcoef:=actualFanJet_coeffs P F
  have h0:(Hjet H).coeff 0=actualFanV P F := (hjet 0 (by omega)).trans hcoef.1
  have h1:(Hjet H).coeff 1=-(k+2:ℚ)*actualFanV P F/2 :=
    (hjet 1 (by omega)).trans hcoef.2.1
  have h2:(Hjet H).coeff 2=(3*(k+2:ℚ)^2-5*(k+2:ℚ))*actualFanV P F/24+actualFanG P F/12 :=
    (hjet 2 (by omega)).trans hcoef.2.2
  have hm:hMass H=actualFanV P F := (Hjet_coeffs H).1.symm.trans h0
  have hvol:=actualFanV_real P G hG hunit
  have hprof:∀ s∈F.maxCones,∃ z,NormalProfile P s z :=
    fun s hs=>P.normalProfile_exists G hG hunit hs
  have hGvol:=actualFanG_real P F (fun _=>rfl) hprof hstrict
  constructor
  · rw [hm]
    exact hvol
  have hmoment:=centeredSecondMoment_of_jet H (k+2) (actualFanV P F) (actualFanG P F) h0 (by simpa using h1) (by simpa using h2)
  have hc:=congrArg (fun x:ℚ=>(x:ℝ)) hmoment
  push_cast at hc
  rw [hc,←hm,hGvol]
  ring

#print axioms ehrhart_weighted_variance_identity
end DouaiBarycentric


