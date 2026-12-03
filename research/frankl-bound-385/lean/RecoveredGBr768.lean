import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr768 : chain broadTest (17/64) (1) [(9/32),(19/64),(5/16),(11/32),(3/8),(1/2),(3/4),(7/8),(15/16),(31/32),(63/64),(127/128)]=true:=by decide +kernel
#print axioms RecoveredGBr768
end FranklRecovery.Data
