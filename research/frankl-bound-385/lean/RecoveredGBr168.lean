import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr168 : chain broadTest (1123/8192) (1135/8192) [(2247/16384),(281/2048),(2249/16384),(1125/8192),(2251/16384),(563/4096),(2253/16384),(1127/8192),(2255/16384),(141/1024),(2257/16384),(1129/8192),(2259/16384),(565/4096),(2261/16384),(1131/8192),(2263/16384),(283/2048),(2265/16384),(1133/8192),(2267/16384),(567/4096),(2269/16384)]=true:=by decide +kernel
#print axioms RecoveredGBr168
end FranklRecovery.Data
