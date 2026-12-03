import PackedPieceData092
import PackedCoefAll
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem packedPieceCheck092E00:∀k:Fin 23,packedPiece092.check (packedCoef 0 k) (rowLowersData 0 k)=true:=by decide +kernel
theorem packedPieceCheck092E01:∀k:Fin 23,packedPiece092.check (packedCoef 1 k) (rowLowersData 1 k)=true:=by decide +kernel
theorem packedPieceCheck092E02:∀k:Fin 23,packedPiece092.check (packedCoef 2 k) (rowLowersData 2 k)=true:=by decide +kernel
theorem packedPieceCheck092E03:∀k:Fin 23,packedPiece092.check (packedCoef 3 k) (rowLowersData 3 k)=true:=by decide +kernel
theorem packedPieceCheck092E04:∀k:Fin 23,packedPiece092.check (packedCoef 4 k) (rowLowersData 4 k)=true:=by decide +kernel
theorem packedPieceCheck092E05:∀k:Fin 23,packedPiece092.check (packedCoef 5 k) (rowLowersData 5 k)=true:=by decide +kernel
theorem packedPieceCheck092E06:∀k:Fin 23,packedPiece092.check (packedCoef 6 k) (rowLowersData 6 k)=true:=by decide +kernel
theorem packedPieceCheck092E07:∀k:Fin 23,packedPiece092.check (packedCoef 7 k) (rowLowersData 7 k)=true:=by decide +kernel
theorem packedPieceCheck092E08:∀k:Fin 23,packedPiece092.check (packedCoef 8 k) (rowLowersData 8 k)=true:=by decide +kernel
theorem packedPieceCheck092E09:∀k:Fin 23,packedPiece092.check (packedCoef 9 k) (rowLowersData 9 k)=true:=by decide +kernel
theorem packedPieceCheck092E10:∀k:Fin 23,packedPiece092.check (packedCoef 10 k) (rowLowersData 10 k)=true:=by decide +kernel
theorem packedPieceCheck092E11:∀k:Fin 23,packedPiece092.check (packedCoef 11 k) (rowLowersData 11 k)=true:=by decide +kernel
theorem packedPieceCheck092E12:∀k:Fin 23,packedPiece092.check (packedCoef 12 k) (rowLowersData 12 k)=true:=by decide +kernel
theorem packedPieceCheck092E13:∀k:Fin 23,packedPiece092.check (packedCoef 13 k) (rowLowersData 13 k)=true:=by decide +kernel
theorem packedPieceCheck092E14:∀k:Fin 23,packedPiece092.check (packedCoef 14 k) (rowLowersData 14 k)=true:=by decide +kernel
theorem packedPieceCheck092E15:∀k:Fin 23,packedPiece092.check (packedCoef 15 k) (rowLowersData 15 k)=true:=by decide +kernel
theorem packedPieceCheck092E16:∀k:Fin 23,packedPiece092.check (packedCoef 16 k) (rowLowersData 16 k)=true:=by decide +kernel
theorem packedPieceCheck092E17:∀k:Fin 23,packedPiece092.check (packedCoef 17 k) (rowLowersData 17 k)=true:=by decide +kernel
theorem packedPieceCheck092E18:∀k:Fin 23,packedPiece092.check (packedCoef 18 k) (rowLowersData 18 k)=true:=by decide +kernel
theorem packedPieceCheck092E19:∀k:Fin 23,packedPiece092.check (packedCoef 19 k) (rowLowersData 19 k)=true:=by decide +kernel
theorem packedPieceCheck092E20:∀k:Fin 23,packedPiece092.check (packedCoef 20 k) (rowLowersData 20 k)=true:=by decide +kernel
theorem packedPieceCheck092E21:∀k:Fin 23,packedPiece092.check (packedCoef 21 k) (rowLowersData 21 k)=true:=by decide +kernel
theorem packedPieceCheck092E22:∀k:Fin 23,packedPiece092.check (packedCoef 22 k) (rowLowersData 22 k)=true:=by decide +kernel
theorem packedPieceCheck092E23:∀k:Fin 23,packedPiece092.check (packedCoef 23 k) (rowLowersData 23 k)=true:=by decide +kernel
theorem packedPieceCheck092:∀(e:Fin 24)(k:Fin 23),packedPiece092.check (packedCoef e k) (rowLowersData e k)=true:=by
  intro e k
  fin_cases e
  · exact packedPieceCheck092E00 k
  · exact packedPieceCheck092E01 k
  · exact packedPieceCheck092E02 k
  · exact packedPieceCheck092E03 k
  · exact packedPieceCheck092E04 k
  · exact packedPieceCheck092E05 k
  · exact packedPieceCheck092E06 k
  · exact packedPieceCheck092E07 k
  · exact packedPieceCheck092E08 k
  · exact packedPieceCheck092E09 k
  · exact packedPieceCheck092E10 k
  · exact packedPieceCheck092E11 k
  · exact packedPieceCheck092E12 k
  · exact packedPieceCheck092E13 k
  · exact packedPieceCheck092E14 k
  · exact packedPieceCheck092E15 k
  · exact packedPieceCheck092E16 k
  · exact packedPieceCheck092E17 k
  · exact packedPieceCheck092E18 k
  · exact packedPieceCheck092E19 k
  · exact packedPieceCheck092E20 k
  · exact packedPieceCheck092E21 k
  · exact packedPieceCheck092E22 k
  · exact packedPieceCheck092E23 k
theorem pieceBounds092(e:Fin 24)(k:Fin 23):pieceTree092.toHull.check (coeffRowsData e k) (rowLowersData e k)=true:=
  packed_bound _ _ _ _ _ (packedCoefEq e k) packedPieceEq092 (packedPieceCheck092 e k)
#print axioms pieceBounds092
end FranklRecovery.Features
