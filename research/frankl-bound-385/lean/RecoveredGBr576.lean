import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr576 : chain broadTest (39/256) (315/2048) [(2497/16384),(1249/8192),(2499/16384),(625/4096),(2501/16384),(1251/8192),(2503/16384),(313/2048),(2505/16384),(1253/8192),(2507/16384),(627/4096),(2509/16384),(1255/8192),(2511/16384),(157/1024),(2513/16384),(1257/8192),(2515/16384),(629/4096),(2517/16384),(1259/8192),(2519/16384)]=true:=by decide +kernel
#print axioms RecoveredGBr576
end FranklRecovery.Data
