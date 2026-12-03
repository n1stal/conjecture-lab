import PackedCoef00
import PackedCoef01
import PackedCoef02
import PackedCoef03
import PackedCoef04
import PackedCoef05
import PackedCoef06
import PackedCoef07
import PackedCoef08
import PackedCoef09
import PackedCoef10
import PackedCoef11
import PackedCoef12
import PackedCoef13
import PackedCoef14
import PackedCoef15
import PackedCoef16
import PackedCoef17
import PackedCoef18
import PackedCoef19
import PackedCoef20
import PackedCoef21
import PackedCoef22
import PackedCoef23
namespace FranklRecovery.Features
def packedCoef:Fin 24→Fin 23→List IntBox:=![packedCoef00, packedCoef01, packedCoef02, packedCoef03, packedCoef04, packedCoef05, packedCoef06, packedCoef07, packedCoef08, packedCoef09, packedCoef10, packedCoef11, packedCoef12, packedCoef13, packedCoef14, packedCoef15, packedCoef16, packedCoef17, packedCoef18, packedCoef19, packedCoef20, packedCoef21, packedCoef22, packedCoef23]
theorem packedCoefEq:∀e k,packedCoef e k=List.ofFn (coeffRowsData e k):=by
  intro e k
  fin_cases e
  · exact packedCoefEq00 k
  · exact packedCoefEq01 k
  · exact packedCoefEq02 k
  · exact packedCoefEq03 k
  · exact packedCoefEq04 k
  · exact packedCoefEq05 k
  · exact packedCoefEq06 k
  · exact packedCoefEq07 k
  · exact packedCoefEq08 k
  · exact packedCoefEq09 k
  · exact packedCoefEq10 k
  · exact packedCoefEq11 k
  · exact packedCoefEq12 k
  · exact packedCoefEq13 k
  · exact packedCoefEq14 k
  · exact packedCoefEq15 k
  · exact packedCoefEq16 k
  · exact packedCoefEq17 k
  · exact packedCoefEq18 k
  · exact packedCoefEq19 k
  · exact packedCoefEq20 k
  · exact packedCoefEq21 k
  · exact packedCoefEq22 k
  · exact packedCoefEq23 k
#print axioms packedCoefEq
end FranklRecovery.Features
