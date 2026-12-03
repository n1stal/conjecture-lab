import PackedPieceData180
import PackedCoefAll
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem packedPieceCheck180E00:∀k:Fin 23,packedPiece180.check (packedCoef 0 k) (rowLowersData 0 k)=true:=by decide +kernel
theorem packedPieceCheck180E01:∀k:Fin 23,packedPiece180.check (packedCoef 1 k) (rowLowersData 1 k)=true:=by decide +kernel
theorem packedPieceCheck180E02:∀k:Fin 23,packedPiece180.check (packedCoef 2 k) (rowLowersData 2 k)=true:=by decide +kernel
theorem packedPieceCheck180E03:∀k:Fin 23,packedPiece180.check (packedCoef 3 k) (rowLowersData 3 k)=true:=by decide +kernel
theorem packedPieceCheck180E04:∀k:Fin 23,packedPiece180.check (packedCoef 4 k) (rowLowersData 4 k)=true:=by decide +kernel
theorem packedPieceCheck180E05:∀k:Fin 23,packedPiece180.check (packedCoef 5 k) (rowLowersData 5 k)=true:=by decide +kernel
theorem packedPieceCheck180E06:∀k:Fin 23,packedPiece180.check (packedCoef 6 k) (rowLowersData 6 k)=true:=by decide +kernel
theorem packedPieceCheck180E07:∀k:Fin 23,packedPiece180.check (packedCoef 7 k) (rowLowersData 7 k)=true:=by decide +kernel
theorem packedPieceCheck180E08:∀k:Fin 23,packedPiece180.check (packedCoef 8 k) (rowLowersData 8 k)=true:=by decide +kernel
theorem packedPieceCheck180E09:∀k:Fin 23,packedPiece180.check (packedCoef 9 k) (rowLowersData 9 k)=true:=by decide +kernel
theorem packedPieceCheck180E10:∀k:Fin 23,packedPiece180.check (packedCoef 10 k) (rowLowersData 10 k)=true:=by decide +kernel
theorem packedPieceCheck180E11:∀k:Fin 23,packedPiece180.check (packedCoef 11 k) (rowLowersData 11 k)=true:=by decide +kernel
theorem packedPieceCheck180E12:∀k:Fin 23,packedPiece180.check (packedCoef 12 k) (rowLowersData 12 k)=true:=by decide +kernel
theorem packedPieceCheck180E13:∀k:Fin 23,packedPiece180.check (packedCoef 13 k) (rowLowersData 13 k)=true:=by decide +kernel
theorem packedPieceCheck180E14:∀k:Fin 23,packedPiece180.check (packedCoef 14 k) (rowLowersData 14 k)=true:=by decide +kernel
theorem packedPieceCheck180E15:∀k:Fin 23,packedPiece180.check (packedCoef 15 k) (rowLowersData 15 k)=true:=by decide +kernel
theorem packedPieceCheck180E16:∀k:Fin 23,packedPiece180.check (packedCoef 16 k) (rowLowersData 16 k)=true:=by decide +kernel
theorem packedPieceCheck180E17:∀k:Fin 23,packedPiece180.check (packedCoef 17 k) (rowLowersData 17 k)=true:=by decide +kernel
theorem packedPieceCheck180E18:∀k:Fin 23,packedPiece180.check (packedCoef 18 k) (rowLowersData 18 k)=true:=by decide +kernel
theorem packedPieceCheck180E19:∀k:Fin 23,packedPiece180.check (packedCoef 19 k) (rowLowersData 19 k)=true:=by decide +kernel
theorem packedPieceCheck180E20:∀k:Fin 23,packedPiece180.check (packedCoef 20 k) (rowLowersData 20 k)=true:=by decide +kernel
theorem packedPieceCheck180E21:∀k:Fin 23,packedPiece180.check (packedCoef 21 k) (rowLowersData 21 k)=true:=by decide +kernel
theorem packedPieceCheck180E22:∀k:Fin 23,packedPiece180.check (packedCoef 22 k) (rowLowersData 22 k)=true:=by decide +kernel
theorem packedPieceCheck180E23:∀k:Fin 23,packedPiece180.check (packedCoef 23 k) (rowLowersData 23 k)=true:=by decide +kernel
theorem packedPieceCheck180:∀(e:Fin 24)(k:Fin 23),packedPiece180.check (packedCoef e k) (rowLowersData e k)=true:=by
  intro e k
  fin_cases e
  · exact packedPieceCheck180E00 k
  · exact packedPieceCheck180E01 k
  · exact packedPieceCheck180E02 k
  · exact packedPieceCheck180E03 k
  · exact packedPieceCheck180E04 k
  · exact packedPieceCheck180E05 k
  · exact packedPieceCheck180E06 k
  · exact packedPieceCheck180E07 k
  · exact packedPieceCheck180E08 k
  · exact packedPieceCheck180E09 k
  · exact packedPieceCheck180E10 k
  · exact packedPieceCheck180E11 k
  · exact packedPieceCheck180E12 k
  · exact packedPieceCheck180E13 k
  · exact packedPieceCheck180E14 k
  · exact packedPieceCheck180E15 k
  · exact packedPieceCheck180E16 k
  · exact packedPieceCheck180E17 k
  · exact packedPieceCheck180E18 k
  · exact packedPieceCheck180E19 k
  · exact packedPieceCheck180E20 k
  · exact packedPieceCheck180E21 k
  · exact packedPieceCheck180E22 k
  · exact packedPieceCheck180E23 k
theorem pieceBounds180(e:Fin 24)(k:Fin 23):pieceTree180.toHull.check (coeffRowsData e k) (rowLowersData e k)=true:=
  packed_bound _ _ _ _ _ (packedCoefEq e k) packedPieceEq180 (packedPieceCheck180 e k)
#print axioms pieceBounds180
end FranklRecovery.Features
