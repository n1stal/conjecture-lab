import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr552 : chain broadTest (309/2048) (39/256) [(2473/16384),(1237/8192),(2475/16384),(619/4096),(2477/16384),(1239/8192),(2479/16384),(155/1024),(2481/16384),(1241/8192),(2483/16384),(621/4096),(2485/16384),(1243/8192),(2487/16384),(311/2048),(2489/16384),(1245/8192),(2491/16384),(623/4096),(2493/16384),(1247/8192),(2495/16384)]=true:=by decide +kernel
#print axioms RecoveredGBr552
end FranklRecovery.Data
