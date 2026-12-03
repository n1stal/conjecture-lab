import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr312 : chain broadTest (4701/32768) (4725/32768) [(2351/16384),(4703/32768),(147/1024),(4705/32768),(2353/16384),(4707/32768),(1177/8192),(4709/32768),(2355/16384),(4711/32768),(589/4096),(4713/32768),(2357/16384),(4715/32768),(1179/8192),(4717/32768),(2359/16384),(4719/32768),(295/2048),(4721/32768),(2361/16384),(4723/32768),(1181/8192)]=true:=by decide +kernel
#print axioms RecoveredGBr312
end FranklRecovery.Data
