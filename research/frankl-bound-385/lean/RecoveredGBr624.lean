import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr624 : chain broadTest (159/1024) (1291/8192) [(2545/16384),(1273/8192),(2547/16384),(637/4096),(2549/16384),(1275/8192),(2551/16384),(319/2048),(2553/16384),(1277/8192),(639/4096),(1279/8192),(5/32),(1281/8192),(641/4096),(1283/8192),(321/2048),(1285/8192),(643/4096),(1287/8192),(161/1024),(1289/8192),(645/4096)]=true:=by decide +kernel
#print axioms RecoveredGBr624
end FranklRecovery.Data
