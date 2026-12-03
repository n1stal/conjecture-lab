import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr192 : chain broadTest (1135/8192) (1147/8192) [(2271/16384),(71/512),(2273/16384),(1137/8192),(2275/16384),(569/4096),(2277/16384),(1139/8192),(2279/16384),(285/2048),(2281/16384),(1141/8192),(2283/16384),(571/4096),(2285/16384),(1143/8192),(2287/16384),(143/1024),(2289/16384),(1145/8192),(2291/16384),(573/4096),(2293/16384)]=true:=by decide +kernel
#print axioms RecoveredGBr192
end FranklRecovery.Data
