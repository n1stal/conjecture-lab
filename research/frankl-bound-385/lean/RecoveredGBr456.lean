import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr456 : chain broadTest (4845/32768) (4869/32768) [(2423/16384),(4847/32768),(303/2048),(4849/32768),(2425/16384),(4851/32768),(1213/8192),(4853/32768),(2427/16384),(4855/32768),(607/4096),(4857/32768),(2429/16384),(4859/32768),(1215/8192),(4861/32768),(2431/16384),(4863/32768),(19/128),(4865/32768),(2433/16384),(4867/32768),(1217/8192)]=true:=by decide +kernel
#print axioms RecoveredGBr456
end FranklRecovery.Data
