import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr504 : chain broadTest (4893/32768) (4917/32768) [(2447/16384),(4895/32768),(153/1024),(4897/32768),(2449/16384),(4899/32768),(1225/8192),(4901/32768),(2451/16384),(4903/32768),(613/4096),(4905/32768),(2453/16384),(4907/32768),(1227/8192),(4909/32768),(2455/16384),(4911/32768),(307/2048),(4913/32768),(2457/16384),(4915/32768),(1229/8192)]=true:=by decide +kernel
#print axioms RecoveredGBr504
end FranklRecovery.Data
