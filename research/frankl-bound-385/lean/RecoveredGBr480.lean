import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr480 : chain broadTest (4869/32768) (4893/32768) [(2435/16384),(4871/32768),(609/4096),(4873/32768),(2437/16384),(4875/32768),(1219/8192),(4877/32768),(2439/16384),(4879/32768),(305/2048),(4881/32768),(2441/16384),(4883/32768),(1221/8192),(4885/32768),(2443/16384),(4887/32768),(611/4096),(4889/32768),(2445/16384),(4891/32768),(1223/8192)]=true:=by decide +kernel
#print axioms RecoveredGBr480
end FranklRecovery.Data
