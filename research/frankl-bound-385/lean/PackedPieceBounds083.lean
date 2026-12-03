import PackedPieceData083
import PackedCoefAll
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem packedPieceCheck083E00:∀k:Fin 23,packedPiece083.check (packedCoef 0 k) (rowLowersData 0 k)=true:=by decide +kernel
theorem packedPieceCheck083E01:∀k:Fin 23,packedPiece083.check (packedCoef 1 k) (rowLowersData 1 k)=true:=by decide +kernel
theorem packedPieceCheck083E02:∀k:Fin 23,packedPiece083.check (packedCoef 2 k) (rowLowersData 2 k)=true:=by decide +kernel
theorem packedPieceCheck083E03:∀k:Fin 23,packedPiece083.check (packedCoef 3 k) (rowLowersData 3 k)=true:=by decide +kernel
theorem packedPieceCheck083E04:∀k:Fin 23,packedPiece083.check (packedCoef 4 k) (rowLowersData 4 k)=true:=by decide +kernel
theorem packedPieceCheck083E05:∀k:Fin 23,packedPiece083.check (packedCoef 5 k) (rowLowersData 5 k)=true:=by decide +kernel
theorem packedPieceCheck083E06:∀k:Fin 23,packedPiece083.check (packedCoef 6 k) (rowLowersData 6 k)=true:=by decide +kernel
theorem packedPieceCheck083E07:∀k:Fin 23,packedPiece083.check (packedCoef 7 k) (rowLowersData 7 k)=true:=by decide +kernel
theorem packedPieceCheck083E08:∀k:Fin 23,packedPiece083.check (packedCoef 8 k) (rowLowersData 8 k)=true:=by decide +kernel
theorem packedPieceCheck083E09:∀k:Fin 23,packedPiece083.check (packedCoef 9 k) (rowLowersData 9 k)=true:=by decide +kernel
theorem packedPieceCheck083E10:∀k:Fin 23,packedPiece083.check (packedCoef 10 k) (rowLowersData 10 k)=true:=by decide +kernel
theorem packedPieceCheck083E11:∀k:Fin 23,packedPiece083.check (packedCoef 11 k) (rowLowersData 11 k)=true:=by decide +kernel
theorem packedPieceCheck083E12:∀k:Fin 23,packedPiece083.check (packedCoef 12 k) (rowLowersData 12 k)=true:=by decide +kernel
theorem packedPieceCheck083E13:∀k:Fin 23,packedPiece083.check (packedCoef 13 k) (rowLowersData 13 k)=true:=by decide +kernel
theorem packedPieceCheck083E14:∀k:Fin 23,packedPiece083.check (packedCoef 14 k) (rowLowersData 14 k)=true:=by decide +kernel
theorem packedPieceCheck083E15:∀k:Fin 23,packedPiece083.check (packedCoef 15 k) (rowLowersData 15 k)=true:=by decide +kernel
theorem packedPieceCheck083E16:∀k:Fin 23,packedPiece083.check (packedCoef 16 k) (rowLowersData 16 k)=true:=by decide +kernel
theorem packedPieceCheck083E17:∀k:Fin 23,packedPiece083.check (packedCoef 17 k) (rowLowersData 17 k)=true:=by decide +kernel
theorem packedPieceCheck083E18:∀k:Fin 23,packedPiece083.check (packedCoef 18 k) (rowLowersData 18 k)=true:=by decide +kernel
theorem packedPieceCheck083E19:∀k:Fin 23,packedPiece083.check (packedCoef 19 k) (rowLowersData 19 k)=true:=by decide +kernel
theorem packedPieceCheck083E20:∀k:Fin 23,packedPiece083.check (packedCoef 20 k) (rowLowersData 20 k)=true:=by decide +kernel
theorem packedPieceCheck083E21:∀k:Fin 23,packedPiece083.check (packedCoef 21 k) (rowLowersData 21 k)=true:=by decide +kernel
theorem packedPieceCheck083E22:∀k:Fin 23,packedPiece083.check (packedCoef 22 k) (rowLowersData 22 k)=true:=by decide +kernel
theorem packedPieceCheck083E23:∀k:Fin 23,packedPiece083.check (packedCoef 23 k) (rowLowersData 23 k)=true:=by decide +kernel
theorem packedPieceCheck083:∀(e:Fin 24)(k:Fin 23),packedPiece083.check (packedCoef e k) (rowLowersData e k)=true:=by
  intro e k
  fin_cases e
  · exact packedPieceCheck083E00 k
  · exact packedPieceCheck083E01 k
  · exact packedPieceCheck083E02 k
  · exact packedPieceCheck083E03 k
  · exact packedPieceCheck083E04 k
  · exact packedPieceCheck083E05 k
  · exact packedPieceCheck083E06 k
  · exact packedPieceCheck083E07 k
  · exact packedPieceCheck083E08 k
  · exact packedPieceCheck083E09 k
  · exact packedPieceCheck083E10 k
  · exact packedPieceCheck083E11 k
  · exact packedPieceCheck083E12 k
  · exact packedPieceCheck083E13 k
  · exact packedPieceCheck083E14 k
  · exact packedPieceCheck083E15 k
  · exact packedPieceCheck083E16 k
  · exact packedPieceCheck083E17 k
  · exact packedPieceCheck083E18 k
  · exact packedPieceCheck083E19 k
  · exact packedPieceCheck083E20 k
  · exact packedPieceCheck083E21 k
  · exact packedPieceCheck083E22 k
  · exact packedPieceCheck083E23 k
theorem pieceBounds083(e:Fin 24)(k:Fin 23):pieceTree083.toHull.check (coeffRowsData e k) (rowLowersData e k)=true:=
  packed_bound _ _ _ _ _ (packedCoefEq e k) packedPieceEq083 (packedPieceCheck083 e k)
#print axioms pieceBounds083
end FranklRecovery.Features
