import RecoveredArcTree
open FranklMaxCert FranklEntropy
noncomputable section
namespace FranklRecovery.ArcBox
open Scalar IBox QBox
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
def seg:Fin 6→QBox:=![⟨0,2/5⟩,⟨2/5,1/2⟩,⟨1/2,57/100⟩,⟨57/100,139/200⟩,⟨139/200,7/8⟩,⟨7/8,1⟩]
def tag:Fin 6→Regime:=![.base,.linear,.calibrated,.arc,.base,.base]
theorem sseg {x:ℝ}(x0:0≤x)(x1:x≤1):∃i:Fin 6,(seg i).Mem x ∧ regime x=tag i:=by
  by_cases b:x<2/5
  · refine ⟨0,?_,?_⟩
    · norm_num [seg,Mem];exact ⟨x0,b.le⟩
    · change regime x=.base
      unfold regime
      rw [ite_eq_right (show ¬(57/100≤x ∧ x≤139/200) from fun m=>by linarith [m.1]),
        ite_eq_right (show ¬(2/5≤x ∧ x≤1/2) from fun m=>by linarith [m.1]),
        ite_eq_right (show ¬(1/2<x ∧ x≤67/100) from fun m=>by linarith [m.1])]
  by_cases l:x≤1/2
  · refine ⟨1,?_,?_⟩
    · norm_num [seg,Mem];exact ⟨le_of_not_gt b,l⟩
    · change regime x=.linear
      unfold regime
      rw [ite_eq_right (show ¬(57/100≤x ∧ x≤139/200) from fun m=>by linarith [m.1]),
        ite_eq_left (show 2/5≤x ∧ x≤1/2 from ⟨le_of_not_gt b,l⟩)]
  by_cases z:x<57/100
  · refine ⟨2,?_,?_⟩
    · norm_num [seg,Mem];exact ⟨le_of_not_ge l,z.le⟩
    · change regime x=.calibrated
      unfold regime
      rw [ite_eq_right (show ¬(57/100≤x ∧ x≤139/200) from fun m=>by linarith [m.1]),
        ite_eq_right (show ¬(2/5≤x ∧ x≤1/2) from fun m=>l m.2),
        ite_eq_left (show 1/2<x ∧ x≤67/100 from ⟨lt_of_not_ge l,by linarith⟩)]
  by_cases a:x≤139/200
  · refine ⟨3,?_,?_⟩
    · norm_num [seg,Mem];exact ⟨le_of_not_gt z,a⟩
    · simp [regime,tag,le_of_not_gt z,a]
  have B:regime x=.base:=by
    unfold regime
    rw [ite_eq_right (show ¬(57/100≤x ∧ x≤139/200) from fun m=>a m.2),
      ite_eq_right (show ¬(2/5≤x ∧ x≤1/2) from fun m=>l m.2),
      ite_eq_right (show ¬(1/2<x ∧ x≤67/100) from fun m=>by linarith [m.2])]
  by_cases s:x≤7/8
  · refine ⟨4,?_,?_⟩
    · norm_num [seg,Mem];exact ⟨le_of_not_ge a,s⟩
    · simpa [tag] using B
  refine ⟨5,?_,?_⟩
  · norm_num [seg,Mem];exact ⟨le_of_not_ge s,x1⟩
  · simpa [tag] using B

def piece(p r:Fin 6):Prop:=Region (seg p) (seg r) (tag p) (tag r)
theorem piece_base (p r:Fin 6)(bp:tag p=.base)(br:tag r=.base)
    (hp:0≤(seg p).lo ∧ (seg p).hi≤1)(hr:0≤(seg r).lo ∧ (seg r).hi≤1):piece p r:=by
  intro x y hx hy ex ey wx wy
  have X:=x_unit hp.1 hp.2 hx
  have Y:=x_unit hr.1 hr.2 hy
  exact base_bound X.1 X.2 Y.1 Y.2 wx wy (ex.trans bp) (ey.trans br)
theorem from_sectors (h:∀i j:Fin 6,i≤j→piece i j){x y:ℝ}(x0:0≤x)(x1:x≤1)(y0:0≤y)(y1:y≤1)
    (wx:0≤W x)(wy:0≤W y):Bound x y:=by
  obtain ⟨i,hx,ex⟩:=sseg x0 x1
  obtain ⟨j,hy,ey⟩:=sseg y0 y1
  rcases le_total i j with a|b
  · exact h i j a x y hx hy ex ey wx wy
  · exact (bound_swap x y).mpr (h j i b y x hy hx ey ex wy wx)
#print axioms from_sectors
end FranklRecovery.ArcBox
