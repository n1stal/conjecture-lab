import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid128 : chain middleTest (212173/262144) (929311/1048576) [(54003/65536),(219851/262144),(111845/131072),(451219/524288),(227529/262144),(458897/524288),(28921/32768)]=true:=by decide +kernel
#print axioms RecoveredGMid128
end FranklRecovery.Data
