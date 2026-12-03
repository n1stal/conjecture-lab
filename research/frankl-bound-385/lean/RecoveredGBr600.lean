import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr600 : chain broadTest (315/2048) (159/1024) [(2521/16384),(1261/8192),(2523/16384),(631/4096),(2525/16384),(1263/8192),(2527/16384),(79/512),(2529/16384),(1265/8192),(2531/16384),(633/4096),(2533/16384),(1267/8192),(2535/16384),(317/2048),(2537/16384),(1269/8192),(2539/16384),(635/4096),(2541/16384),(1271/8192),(2543/16384)]=true:=by decide +kernel
#print axioms RecoveredGBr600
end FranklRecovery.Data
