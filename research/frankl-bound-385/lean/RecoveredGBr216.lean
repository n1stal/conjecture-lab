import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr216 : chain broadTest (1147/8192) (4629/32768) [(2295/16384),(287/2048),(2297/16384),(1149/8192),(2299/16384),(575/4096),(2301/16384),(1151/8192),(2303/16384),(9/64),(2305/16384),(1153/8192),(2307/16384),(577/4096),(2309/16384),(1155/8192),(2311/16384),(4623/32768),(289/2048),(4625/32768),(2313/16384),(4627/32768),(1157/8192)]=true:=by decide +kernel
#print axioms RecoveredGBr216
end FranklRecovery.Data
