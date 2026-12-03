import PackedPieceData122
import PackedCoefAll
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem packedPieceCheck122E00:∀k:Fin 23,packedPiece122.check (packedCoef 0 k) (rowLowersData 0 k)=true:=by decide +kernel
theorem packedPieceCheck122E01:∀k:Fin 23,packedPiece122.check (packedCoef 1 k) (rowLowersData 1 k)=true:=by decide +kernel
theorem packedPieceCheck122E02:∀k:Fin 23,packedPiece122.check (packedCoef 2 k) (rowLowersData 2 k)=true:=by decide +kernel
theorem packedPieceCheck122E03:∀k:Fin 23,packedPiece122.check (packedCoef 3 k) (rowLowersData 3 k)=true:=by decide +kernel
theorem packedPieceCheck122E04:∀k:Fin 23,packedPiece122.check (packedCoef 4 k) (rowLowersData 4 k)=true:=by decide +kernel
theorem packedPieceCheck122E05:∀k:Fin 23,packedPiece122.check (packedCoef 5 k) (rowLowersData 5 k)=true:=by decide +kernel
theorem packedPieceCheck122E06:∀k:Fin 23,packedPiece122.check (packedCoef 6 k) (rowLowersData 6 k)=true:=by decide +kernel
theorem packedPieceCheck122E07:∀k:Fin 23,packedPiece122.check (packedCoef 7 k) (rowLowersData 7 k)=true:=by decide +kernel
theorem packedPieceCheck122E08:∀k:Fin 23,packedPiece122.check (packedCoef 8 k) (rowLowersData 8 k)=true:=by decide +kernel
theorem packedPieceCheck122E09:∀k:Fin 23,packedPiece122.check (packedCoef 9 k) (rowLowersData 9 k)=true:=by decide +kernel
theorem packedPieceCheck122E10:∀k:Fin 23,packedPiece122.check (packedCoef 10 k) (rowLowersData 10 k)=true:=by decide +kernel
theorem packedPieceCheck122E11:∀k:Fin 23,packedPiece122.check (packedCoef 11 k) (rowLowersData 11 k)=true:=by decide +kernel
theorem packedPieceCheck122E12:∀k:Fin 23,packedPiece122.check (packedCoef 12 k) (rowLowersData 12 k)=true:=by decide +kernel
theorem packedPieceCheck122E13:∀k:Fin 23,packedPiece122.check (packedCoef 13 k) (rowLowersData 13 k)=true:=by decide +kernel
theorem packedPieceCheck122E14:∀k:Fin 23,packedPiece122.check (packedCoef 14 k) (rowLowersData 14 k)=true:=by decide +kernel
theorem packedPieceCheck122E15:∀k:Fin 23,packedPiece122.check (packedCoef 15 k) (rowLowersData 15 k)=true:=by decide +kernel
theorem packedPieceCheck122E16:∀k:Fin 23,packedPiece122.check (packedCoef 16 k) (rowLowersData 16 k)=true:=by decide +kernel
theorem packedPieceCheck122E17:∀k:Fin 23,packedPiece122.check (packedCoef 17 k) (rowLowersData 17 k)=true:=by decide +kernel
theorem packedPieceCheck122E18:∀k:Fin 23,packedPiece122.check (packedCoef 18 k) (rowLowersData 18 k)=true:=by decide +kernel
theorem packedPieceCheck122E19:∀k:Fin 23,packedPiece122.check (packedCoef 19 k) (rowLowersData 19 k)=true:=by decide +kernel
theorem packedPieceCheck122E20:∀k:Fin 23,packedPiece122.check (packedCoef 20 k) (rowLowersData 20 k)=true:=by decide +kernel
theorem packedPieceCheck122E21:∀k:Fin 23,packedPiece122.check (packedCoef 21 k) (rowLowersData 21 k)=true:=by decide +kernel
theorem packedPieceCheck122E22:∀k:Fin 23,packedPiece122.check (packedCoef 22 k) (rowLowersData 22 k)=true:=by decide +kernel
theorem packedPieceCheck122E23:∀k:Fin 23,packedPiece122.check (packedCoef 23 k) (rowLowersData 23 k)=true:=by decide +kernel
theorem packedPieceCheck122:∀(e:Fin 24)(k:Fin 23),packedPiece122.check (packedCoef e k) (rowLowersData e k)=true:=by
  intro e k
  fin_cases e
  · exact packedPieceCheck122E00 k
  · exact packedPieceCheck122E01 k
  · exact packedPieceCheck122E02 k
  · exact packedPieceCheck122E03 k
  · exact packedPieceCheck122E04 k
  · exact packedPieceCheck122E05 k
  · exact packedPieceCheck122E06 k
  · exact packedPieceCheck122E07 k
  · exact packedPieceCheck122E08 k
  · exact packedPieceCheck122E09 k
  · exact packedPieceCheck122E10 k
  · exact packedPieceCheck122E11 k
  · exact packedPieceCheck122E12 k
  · exact packedPieceCheck122E13 k
  · exact packedPieceCheck122E14 k
  · exact packedPieceCheck122E15 k
  · exact packedPieceCheck122E16 k
  · exact packedPieceCheck122E17 k
  · exact packedPieceCheck122E18 k
  · exact packedPieceCheck122E19 k
  · exact packedPieceCheck122E20 k
  · exact packedPieceCheck122E21 k
  · exact packedPieceCheck122E22 k
  · exact packedPieceCheck122E23 k
theorem pieceBounds122(e:Fin 24)(k:Fin 23):pieceTree122.toHull.check (coeffRowsData e k) (rowLowersData e k)=true:=
  packed_bound _ _ _ _ _ (packedCoefEq e k) packedPieceEq122 (packedPieceCheck122 e k)
#print axioms pieceBounds122
end FranklRecovery.Features
