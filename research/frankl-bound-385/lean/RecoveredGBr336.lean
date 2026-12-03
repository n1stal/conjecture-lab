import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr336 : chain broadTest (4725/32768) (4749/32768) [(2363/16384),(4727/32768),(591/4096),(4729/32768),(2365/16384),(4731/32768),(1183/8192),(4733/32768),(2367/16384),(4735/32768),(37/256),(4737/32768),(2369/16384),(4739/32768),(1185/8192),(4741/32768),(2371/16384),(4743/32768),(593/4096),(4745/32768),(2373/16384),(4747/32768),(1187/8192)]=true:=by decide +kernel
#print axioms RecoveredGBr336
end FranklRecovery.Data
