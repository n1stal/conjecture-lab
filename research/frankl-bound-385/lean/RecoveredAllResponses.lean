import RecoveredAllArcBundled
import RecoveredNativeFixedOffers
noncomputable section
open Real FranklEntropy
namespace FranklRecovery.Verified
open Scalar Features Native
theorem arc (s t:ℝ)(s0:0≤s)(s1:s≤1)(t0:0≤t)(t1:t≤1):
    entropyDefect s t+amp s*amp t-1/1250≤q*binEntropy (adaptiveZero DArc s t):=by
  have h:=ArcData.arc_from_gates s0 s1 t0 t1 (nonnegative_W s s0 s1) (nonnegative_W t t0 t1)
  change entropyDefect s t+amp s*amp t≤q*binEntropy (s*t+fArc s*fArc t)+1/1250 at h
  change entropyDefect s t+amp s*amp t-1/1250≤q*binEntropy (s*t+fArc s*fArc t)
  linarith only [h]
#print axioms arc
#print axioms knot_verified
#print axioms broad
end FranklRecovery.Verified
