import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid104 : chain middleTest (737361/1048576) (752717/1048576) [(1478561/2097152),(46325/65536),(1486239/2097152),(745039/1048576),(1493917/2097152),(374439/524288),(1501595/2097152)]=true:=by decide +kernel
#print axioms RecoveredGMid104
end FranklRecovery.Data
