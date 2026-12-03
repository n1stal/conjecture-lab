import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr144 : chain broadTest (555/4096) (1123/8192) [(1111/8192),(139/1024),(2225/16384),(1113/8192),(2227/16384),(557/4096),(2229/16384),(1115/8192),(2231/16384),(279/2048),(2233/16384),(1117/8192),(2235/16384),(559/4096),(2237/16384),(1119/8192),(2239/16384),(35/256),(2241/16384),(1121/8192),(2243/16384),(561/4096),(2245/16384)]=true:=by decide +kernel
#print axioms RecoveredGBr144
end FranklRecovery.Data
