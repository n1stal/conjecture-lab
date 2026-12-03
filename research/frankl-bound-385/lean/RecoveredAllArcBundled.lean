import RecoveredArcSectors
import RecoveredArcBundledPiece01
import RecoveredArcBundledPiece02
import RecoveredArcBundledPiece03
import RecoveredArcBundledPiece11
import RecoveredArcBundledPiece12
import RecoveredArcBundledPiece13
import RecoveredArcBundledPiece14
import RecoveredArcBundledPiece15
import RecoveredArcBundledPiece22
import RecoveredArcBundledPiece23
import RecoveredArcBundledPiece24
import RecoveredArcBundledPiece25
import RecoveredArcBundledPiece33
import RecoveredArcBundledPiece34
import RecoveredArcBundledPiece35
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData

theorem base00 :piece 0 0 := piece_base _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem base04 :piece 0 4 := piece_base _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem base05 :piece 0 5 := piece_base _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem base44 :piece 4 4 := piece_base _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem base45 :piece 4 5 := piece_base _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem base55 :piece 5 5 := piece_base _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem arc_from_gates {x y:ℝ}(x0:0≤x)(x1:x≤1)(y0:0≤y)(y1:y≤1)(wx:0≤W x)(wy:0≤W y):Bound x y:=by
  refine from_sectors ?_ x0 x1 y0 y1 wx wy
  intro i j h
  fin_cases i <;> fin_cases j
  · exact base00
  · exact RecoveredArcPiece01
  · exact RecoveredArcPiece02
  · exact RecoveredArcPiece03
  · exact base04
  · exact base05
  · exact False.elim ((show ¬ ((1:Fin 6) ≤ (0:Fin 6)) by decide +kernel) h)
  · exact RecoveredArcPiece11
  · exact RecoveredArcPiece12
  · exact RecoveredArcPiece13
  · exact RecoveredArcPiece14
  · exact RecoveredArcPiece15
  · exact False.elim ((show ¬ ((2:Fin 6) ≤ (0:Fin 6)) by decide +kernel) h)
  · exact False.elim ((show ¬ ((2:Fin 6) ≤ (1:Fin 6)) by decide +kernel) h)
  · exact RecoveredArcPiece22
  · exact RecoveredArcPiece23
  · exact RecoveredArcPiece24
  · exact RecoveredArcPiece25
  · exact False.elim ((show ¬ ((3:Fin 6) ≤ (0:Fin 6)) by decide +kernel) h)
  · exact False.elim ((show ¬ ((3:Fin 6) ≤ (1:Fin 6)) by decide +kernel) h)
  · exact False.elim ((show ¬ ((3:Fin 6) ≤ (2:Fin 6)) by decide +kernel) h)
  · exact RecoveredArcPiece33
  · exact RecoveredArcPiece34
  · exact RecoveredArcPiece35
  · exact False.elim ((show ¬ ((4:Fin 6) ≤ (0:Fin 6)) by decide +kernel) h)
  · exact False.elim ((show ¬ ((4:Fin 6) ≤ (1:Fin 6)) by decide +kernel) h)
  · exact False.elim ((show ¬ ((4:Fin 6) ≤ (2:Fin 6)) by decide +kernel) h)
  · exact False.elim ((show ¬ ((4:Fin 6) ≤ (3:Fin 6)) by decide +kernel) h)
  · exact base44
  · exact base45
  · exact False.elim ((show ¬ ((5:Fin 6) ≤ (0:Fin 6)) by decide +kernel) h)
  · exact False.elim ((show ¬ ((5:Fin 6) ≤ (1:Fin 6)) by decide +kernel) h)
  · exact False.elim ((show ¬ ((5:Fin 6) ≤ (2:Fin 6)) by decide +kernel) h)
  · exact False.elim ((show ¬ ((5:Fin 6) ≤ (3:Fin 6)) by decide +kernel) h)
  · exact False.elim ((show ¬ ((5:Fin 6) ≤ (4:Fin 6)) by decide +kernel) h)
  · exact base55
#print axioms arc_from_gates

end FranklRecovery.ArcData
