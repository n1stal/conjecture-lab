import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr000 : chain broadTest (0) (3/32) [(1/128),(1/64),(3/128),(1/32),(5/128),(11/256),(3/64),(13/256),(7/128),(15/256),(1/16),(17/256),(9/128),(19/256),(39/512),(5/64),(41/512),(21/256),(43/512),(11/128),(45/512),(23/256),(47/512)]=true:=by decide +kernel
#print axioms RecoveredGBr000
end FranklRecovery.Data
