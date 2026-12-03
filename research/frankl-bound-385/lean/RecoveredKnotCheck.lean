import RecoveredKnotLift
noncomputable section
open Real Set FranklMaxCert
namespace FranklRecovery.Knot
open Features IBox
set_option linter.unusedSimpArgs false
def xQ(i:Fin 59):ℚ:=(knotXRaw i:ℚ)/200
def fQ(i:Fin 59):ℚ:=(knotFRaw i:ℚ)/10000000
def tQ(i:Fin 59):ℚ:=(knotTRaw i:ℚ)/10000000
def pQ(i j:Fin 59):ℚ:=xQ i*xQ j+fQ i*fQ j
def scaledQ(i j:Fin 59):ℚ:=(69314718055994530942/10^20)*tQ i*tQ j
def check(i j:Fin 59):Bool:=
  match LayerLog.hX (pQ i j) with | none=>false | some h=>decide (scaledQ i j≤h.lo)
theorem check_sound {i j:Fin 59}(run:check i j=true):
    offer (knotX i) (knotF i) (knotT i) (knotX j) (knotF j) (knotT j):=by
  unfold check at run
  split at run
  next=>contradiction
  next H h=>
    have b:scaledQ i j≤H.lo:=of_decide_eq_true run
    have e:=LayerLog.hX_sound h
    have B:(scaledQ i j:ℝ)≤H.lo:=by exact_mod_cast b
    have Q:(log 2*knotT i*knotT j)≤((69314718055994530942/10^20:ℝ)*knotT i*knotT j):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
       FranklMaxCert.log_two_20digits.2 (good_knot i).t0) (good_knot j).t0
    unfold scaledQ tQ at B
    unfold pQ xQ fQ at e
    push_cast at B e
    exact Q.trans (B.trans e.1)
def row (i:Fin 59):Bool:=(List.finRange 59).all (fun j=>decide (j < i) || check i j)
theorem row_sound {i j:Fin 59}(R:row i=true)(h:i≤j):check i j=true:=by
  have G:=List.all_eq_true.mp R j (List.mem_finRange j)
  have n:¬j < i:=not_lt.mpr h
  simpa [n] using G
theorem all_row_sound (R:∀i:Fin 59,row i=true) {x y:ℝ}(x0:0≤x)(x1:x≤1)(y0:0≤y)(y1:y≤1):
    log 2*T x*T y≤binEntropy (x*y+fT x*fT y):=by
  apply grid_lift _ x0 x1 y0 y1
  intro i j
  rcases le_total i j with h|h
  · exact check_sound (row_sound (R _) h)
  · exact offer_swap (check_sound (row_sound (R _) h))

#print axioms check_sound
#print axioms all_row_sound
end FranklRecovery.Knot
