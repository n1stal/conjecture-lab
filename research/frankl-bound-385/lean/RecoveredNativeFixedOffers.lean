import RecoveredBaseDominance
import RecoveredAllBr
import RecoveredAllKnot
noncomputable section
open Real FranklEntropy
namespace FranklRecovery.Verified
open Scalar Features Native

/-- The exact tabulated knot response on all [0,1]², by independent
directed checks on every one of 1770 anchor pairs and concave interpolation. -/
theorem knot_verified (s t:ℝ)(s0:0≤s)(s1:s≤1)(t0:0≤t)(t1:t≤1):
    Q*T s*T t≤q*binEntropy (adaptiveZero DKnot s t):=
  Native.knot Data.allKnotRows s t s0 s1 t0 t1
theorem broad (s:ℝ)(s0:0≤s)(s1:s≤1):binEntropy s≤4/5*ph s+27/400:=
  Data.RecoveredAllBr s s0 s1
#print axioms knot_verified
#print axioms broad
end FranklRecovery.Verified
