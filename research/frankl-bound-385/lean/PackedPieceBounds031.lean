import PackedPieceData031
import PackedCoefAll
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem packedPieceCheck031E00:∀k:Fin 23,packedPiece031.check (packedCoef 0 k) (rowLowersData 0 k)=true:=by decide +kernel
theorem packedPieceCheck031E01:∀k:Fin 23,packedPiece031.check (packedCoef 1 k) (rowLowersData 1 k)=true:=by decide +kernel
theorem packedPieceCheck031E02:∀k:Fin 23,packedPiece031.check (packedCoef 2 k) (rowLowersData 2 k)=true:=by decide +kernel
theorem packedPieceCheck031E03:∀k:Fin 23,packedPiece031.check (packedCoef 3 k) (rowLowersData 3 k)=true:=by decide +kernel
theorem packedPieceCheck031E04:∀k:Fin 23,packedPiece031.check (packedCoef 4 k) (rowLowersData 4 k)=true:=by decide +kernel
theorem packedPieceCheck031E05:∀k:Fin 23,packedPiece031.check (packedCoef 5 k) (rowLowersData 5 k)=true:=by decide +kernel
theorem packedPieceCheck031E06:∀k:Fin 23,packedPiece031.check (packedCoef 6 k) (rowLowersData 6 k)=true:=by decide +kernel
theorem packedPieceCheck031E07:∀k:Fin 23,packedPiece031.check (packedCoef 7 k) (rowLowersData 7 k)=true:=by decide +kernel
theorem packedPieceCheck031E08:∀k:Fin 23,packedPiece031.check (packedCoef 8 k) (rowLowersData 8 k)=true:=by decide +kernel
theorem packedPieceCheck031E09:∀k:Fin 23,packedPiece031.check (packedCoef 9 k) (rowLowersData 9 k)=true:=by decide +kernel
theorem packedPieceCheck031E10:∀k:Fin 23,packedPiece031.check (packedCoef 10 k) (rowLowersData 10 k)=true:=by decide +kernel
theorem packedPieceCheck031E11:∀k:Fin 23,packedPiece031.check (packedCoef 11 k) (rowLowersData 11 k)=true:=by decide +kernel
theorem packedPieceCheck031E12:∀k:Fin 23,packedPiece031.check (packedCoef 12 k) (rowLowersData 12 k)=true:=by decide +kernel
theorem packedPieceCheck031E13:∀k:Fin 23,packedPiece031.check (packedCoef 13 k) (rowLowersData 13 k)=true:=by decide +kernel
theorem packedPieceCheck031E14:∀k:Fin 23,packedPiece031.check (packedCoef 14 k) (rowLowersData 14 k)=true:=by decide +kernel
theorem packedPieceCheck031E15:∀k:Fin 23,packedPiece031.check (packedCoef 15 k) (rowLowersData 15 k)=true:=by decide +kernel
theorem packedPieceCheck031E16:∀k:Fin 23,packedPiece031.check (packedCoef 16 k) (rowLowersData 16 k)=true:=by decide +kernel
theorem packedPieceCheck031E17:∀k:Fin 23,packedPiece031.check (packedCoef 17 k) (rowLowersData 17 k)=true:=by decide +kernel
theorem packedPieceCheck031E18:∀k:Fin 23,packedPiece031.check (packedCoef 18 k) (rowLowersData 18 k)=true:=by decide +kernel
theorem packedPieceCheck031E19:∀k:Fin 23,packedPiece031.check (packedCoef 19 k) (rowLowersData 19 k)=true:=by decide +kernel
theorem packedPieceCheck031E20:∀k:Fin 23,packedPiece031.check (packedCoef 20 k) (rowLowersData 20 k)=true:=by decide +kernel
theorem packedPieceCheck031E21:∀k:Fin 23,packedPiece031.check (packedCoef 21 k) (rowLowersData 21 k)=true:=by decide +kernel
theorem packedPieceCheck031E22:∀k:Fin 23,packedPiece031.check (packedCoef 22 k) (rowLowersData 22 k)=true:=by decide +kernel
theorem packedPieceCheck031E23:∀k:Fin 23,packedPiece031.check (packedCoef 23 k) (rowLowersData 23 k)=true:=by decide +kernel
theorem packedPieceCheck031:∀(e:Fin 24)(k:Fin 23),packedPiece031.check (packedCoef e k) (rowLowersData e k)=true:=by
  intro e k
  fin_cases e
  · exact packedPieceCheck031E00 k
  · exact packedPieceCheck031E01 k
  · exact packedPieceCheck031E02 k
  · exact packedPieceCheck031E03 k
  · exact packedPieceCheck031E04 k
  · exact packedPieceCheck031E05 k
  · exact packedPieceCheck031E06 k
  · exact packedPieceCheck031E07 k
  · exact packedPieceCheck031E08 k
  · exact packedPieceCheck031E09 k
  · exact packedPieceCheck031E10 k
  · exact packedPieceCheck031E11 k
  · exact packedPieceCheck031E12 k
  · exact packedPieceCheck031E13 k
  · exact packedPieceCheck031E14 k
  · exact packedPieceCheck031E15 k
  · exact packedPieceCheck031E16 k
  · exact packedPieceCheck031E17 k
  · exact packedPieceCheck031E18 k
  · exact packedPieceCheck031E19 k
  · exact packedPieceCheck031E20 k
  · exact packedPieceCheck031E21 k
  · exact packedPieceCheck031E22 k
  · exact packedPieceCheck031E23 k
theorem pieceBounds031(e:Fin 24)(k:Fin 23):pieceTree031.toHull.check (coeffRowsData e k) (rowLowersData e k)=true:=
  packed_bound _ _ _ _ _ (packedCoefEq e k) packedPieceEq031 (packedPieceCheck031 e k)
#print axioms pieceBounds031
end FranklRecovery.Features
