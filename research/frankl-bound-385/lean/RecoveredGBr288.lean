import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr288 : chain broadTest (4677/32768) (4701/32768) [(2339/16384),(4679/32768),(585/4096),(4681/32768),(2341/16384),(4683/32768),(1171/8192),(4685/32768),(2343/16384),(4687/32768),(293/2048),(4689/32768),(2345/16384),(4691/32768),(1173/8192),(4693/32768),(2347/16384),(4695/32768),(587/4096),(4697/32768),(2349/16384),(4699/32768),(1175/8192)]=true:=by decide +kernel
#print axioms RecoveredGBr288
end FranklRecovery.Data
