import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr240 : chain broadTest (4629/32768) (4653/32768) [(2315/16384),(4631/32768),(579/4096),(4633/32768),(2317/16384),(4635/32768),(1159/8192),(4637/32768),(2319/16384),(4639/32768),(145/1024),(4641/32768),(2321/16384),(4643/32768),(1161/8192),(4645/32768),(2323/16384),(4647/32768),(581/4096),(4649/32768),(2325/16384),(4651/32768),(1163/8192)]=true:=by decide +kernel
#print axioms RecoveredGBr240
end FranklRecovery.Data
