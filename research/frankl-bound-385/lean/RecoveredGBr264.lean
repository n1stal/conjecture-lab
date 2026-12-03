import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr264 : chain broadTest (4653/32768) (4677/32768) [(2327/16384),(4655/32768),(291/2048),(4657/32768),(2329/16384),(4659/32768),(1165/8192),(4661/32768),(2331/16384),(4663/32768),(583/4096),(4665/32768),(2333/16384),(4667/32768),(1167/8192),(4669/32768),(2335/16384),(4671/32768),(73/512),(4673/32768),(2337/16384),(4675/32768),(1169/8192)]=true:=by decide +kernel
#print axioms RecoveredGBr264
end FranklRecovery.Data
