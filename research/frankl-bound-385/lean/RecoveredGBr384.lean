import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr384 : chain broadTest (4773/32768) (4797/32768) [(2387/16384),(4775/32768),(597/4096),(4777/32768),(2389/16384),(4779/32768),(1195/8192),(4781/32768),(2391/16384),(4783/32768),(299/2048),(4785/32768),(2393/16384),(4787/32768),(1197/8192),(4789/32768),(2395/16384),(4791/32768),(599/4096),(4793/32768),(2397/16384),(4795/32768),(1199/8192)]=true:=by decide +kernel
#print axioms RecoveredGBr384
end FranklRecovery.Data
