import RecoveredPlaneData00
import RecoveredPlaneData01
import RecoveredPlaneData02
import RecoveredPlaneData03
import RecoveredPlaneData04
import RecoveredPlaneData05
import RecoveredPlaneData06
import RecoveredPlaneData07
import RecoveredPlaneData08
import RecoveredPlaneData09
import RecoveredPlaneData10
import RecoveredPlaneData11
import RecoveredPlaneData12
import RecoveredPlaneData13
import RecoveredPlaneData14
import RecoveredPlaneData15
import RecoveredPlaneData16
import RecoveredPlaneData17
import RecoveredPlaneData18
import RecoveredPlaneData19
import RecoveredPlaneData20
import RecoveredPlaneData21
import RecoveredPlaneData22
import RecoveredPlaneData23
open scoped BigOperators
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def epData:Fin 24→REndpoint:= ![ep0, ep1, ep2, ep3, ep4, ep5, ep6, ep7, ep8, ep9, ep10, ep11, ep12, ep13, ep14, ep15, ep16, ep17, ep18, ep19, ep20, ep21, ep22, ep23]
def planesData:Fin 24→Fin 23→RPlane:= ![planes0, planes1, planes2, planes3, planes4, planes5, planes6, planes7, planes8, planes9, planes10, planes11, planes12, planes13, planes14, planes15, planes16, planes17, planes18, planes19, planes20, planes21, planes22, planes23]
def coeffRowsData:Fin 24→Fin 23→Row:= ![coeffRows0, coeffRows1, coeffRows2, coeffRows3, coeffRows4, coeffRows5, coeffRows6, coeffRows7, coeffRows8, coeffRows9, coeffRows10, coeffRows11, coeffRows12, coeffRows13, coeffRows14, coeffRows15, coeffRows16, coeffRows17, coeffRows18, coeffRows19, coeffRows20, coeffRows21, coeffRows22, coeffRows23]
def rowLowersData:Fin 24→Fin 23→ℤ:= ![rowLowers0, rowLowers1, rowLowers2, rowLowers3, rowLowers4, rowLowers5, rowLowers6, rowLowers7, rowLowers8, rowLowers9, rowLowers10, rowLowers11, rowLowers12, rowLowers13, rowLowers14, rowLowers15, rowLowers16, rowLowers17, rowLowers18, rowLowers19, rowLowers20, rowLowers21, rowLowers22, rowLowers23]
def endpointLowers:Fin 24→ℤ:= ![endpointLower0, endpointLower1, endpointLower2, endpointLower3, endpointLower4, endpointLower5, endpointLower6, endpointLower7, endpointLower8, endpointLower9, endpointLower10, endpointLower11, endpointLower12, endpointLower13, endpointLower14, endpointLower15, endpointLower16, endpointLower17, endpointLower18, endpointLower19, endpointLower20, endpointLower21, endpointLower22, endpointLower23]
theorem coefChecks:∀j:Fin 24,∀k:Fin 23,coeffCheck (planesData j k) (epData j) (coeffRowsData j k)=true:=by
  intro j
  fin_cases j
  · exact coefCheck0
  · exact coefCheck1
  · exact coefCheck2
  · exact coefCheck3
  · exact coefCheck4
  · exact coefCheck5
  · exact coefCheck6
  · exact coefCheck7
  · exact coefCheck8
  · exact coefCheck9
  · exact coefCheck10
  · exact coefCheck11
  · exact coefCheck12
  · exact coefCheck13
  · exact coefCheck14
  · exact coefCheck15
  · exact coefCheck16
  · exact coefCheck17
  · exact coefCheck18
  · exact coefCheck19
  · exact coefCheck20
  · exact coefCheck21
  · exact coefCheck22
  · exact coefCheck23
theorem guardChecks:∀j:Fin 24,∀k:Fin 23,planeGuards (planesData j k) (epData j)=true:=by
  intro j
  fin_cases j
  · exact guardCheck0
  · exact guardCheck1
  · exact guardCheck2
  · exact guardCheck3
  · exact guardCheck4
  · exact guardCheck5
  · exact guardCheck6
  · exact guardCheck7
  · exact guardCheck8
  · exact guardCheck9
  · exact guardCheck10
  · exact guardCheck11
  · exact guardCheck12
  · exact guardCheck13
  · exact guardCheck14
  · exact guardCheck15
  · exact guardCheck16
  · exact guardCheck17
  · exact guardCheck18
  · exact guardCheck19
  · exact guardCheck20
  · exact guardCheck21
  · exact guardCheck22
  · exact guardCheck23
theorem stripFirst:∀j:Fin 24,(planesData j 0).a=61/320:=by
  intro j
  fin_cases j
  · exact stripFirst0
  · exact stripFirst1
  · exact stripFirst2
  · exact stripFirst3
  · exact stripFirst4
  · exact stripFirst5
  · exact stripFirst6
  · exact stripFirst7
  · exact stripFirst8
  · exact stripFirst9
  · exact stripFirst10
  · exact stripFirst11
  · exact stripFirst12
  · exact stripFirst13
  · exact stripFirst14
  · exact stripFirst15
  · exact stripFirst16
  · exact stripFirst17
  · exact stripFirst18
  · exact stripFirst19
  · exact stripFirst20
  · exact stripFirst21
  · exact stripFirst22
  · exact stripFirst23
theorem stripLast:∀j:Fin 24,(planesData j (Fin.last 22)).b=1:=by
  intro j
  fin_cases j
  · exact stripLast0
  · exact stripLast1
  · exact stripLast2
  · exact stripLast3
  · exact stripLast4
  · exact stripLast5
  · exact stripLast6
  · exact stripLast7
  · exact stripLast8
  · exact stripLast9
  · exact stripLast10
  · exact stripLast11
  · exact stripLast12
  · exact stripLast13
  · exact stripLast14
  · exact stripLast15
  · exact stripLast16
  · exact stripLast17
  · exact stripLast18
  · exact stripLast19
  · exact stripLast20
  · exact stripLast21
  · exact stripLast22
  · exact stripLast23
theorem stripAdj:∀j:Fin 24,∀k:Fin 22,(planesData j k.castSucc).b=(planesData j k.succ).a:=by
  intro j
  fin_cases j
  · exact stripAdj0
  · exact stripAdj1
  · exact stripAdj2
  · exact stripAdj3
  · exact stripAdj4
  · exact stripAdj5
  · exact stripAdj6
  · exact stripAdj7
  · exact stripAdj8
  · exact stripAdj9
  · exact stripAdj10
  · exact stripAdj11
  · exact stripAdj12
  · exact stripAdj13
  · exact stripAdj14
  · exact stripAdj15
  · exact stripAdj16
  · exact stripAdj17
  · exact stripAdj18
  · exact stripAdj19
  · exact stripAdj20
  · exact stripAdj21
  · exact stripAdj22
  · exact stripAdj23
theorem lowChecks:∀j:Fin 24,∀k:Fin 23,endpointLowers j≤rowLowersData j k:=by
  intro j
  fin_cases j
  · exact lowCheck0
  · exact lowCheck1
  · exact lowCheck2
  · exact lowCheck3
  · exact lowCheck4
  · exact lowCheck5
  · exact lowCheck6
  · exact lowCheck7
  · exact lowCheck8
  · exact lowCheck9
  · exact lowCheck10
  · exact lowCheck11
  · exact lowCheck12
  · exact lowCheck13
  · exact lowCheck14
  · exact lowCheck15
  · exact lowCheck16
  · exact lowCheck17
  · exact lowCheck18
  · exact lowCheck19
  · exact lowCheck20
  · exact lowCheck21
  · exact lowCheck22
  · exact lowCheck23
theorem coreMarginInt : (24:ℤ)*5440000000000 < (List.ofFn endpointLowers).sum := by decide +kernel
end FranklRecovery.Features
