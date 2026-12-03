import RecoveredMonotoneRanges
import RecoveredRawPoint
open Real Set FranklMaxCert
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace FranklRecovery.RawMonoRange
open Scalar IBox Features QBox MonoRange
def dxRange (D:Dir)(X:QBox):OB:=endHull D X RawPoint.dxPoint (ShortIBox.dx X)
def wRange (D:Dir)(X:QBox):OB:=endHull D X RawPoint.wPoint (ShortIBox.wRaw X)

theorem dxRange_sound (j:Fin 200)(F:Flags)(hv:coarseCheck j F=true)
    {X:QBox}{x:ℝ}(hsub:xSub X (coarseBox j))(hx:X.Mem x)(h0:0≤X.lo)(h1:X.hi≤1):
    Sound (dxRange F.dx X) (DX x):=by
  apply hull_sound (C:=coarseBox j) hsub hx (coarse_sound j F hv).1 _ (ShortIBox.sdx h0 h1 hx)
  intro a al au
  obtain ⟨l,h⟩:=coarseBox_guard j
  exact RawPoint.dxPoint_sound a (l.trans (by exact_mod_cast al)) ((show a≤(coarseBox j).hi by exact_mod_cast au).trans h)
theorem wRange_sound (j:Fin 200)(F:Flags)(hv:coarseCheck j F=true)
    {X:QBox}{x:ℝ}(hsub:xSub X (coarseBox j))(hx:X.Mem x)(h0:0≤X.lo)(h1:X.hi≤1):
    Sound (wRange F.w X) (W x):=by
  apply hull_sound (C:=coarseBox j) hsub hx (coarse_sound j F hv).2 _ (ShortIBox.swRaw h0 h1 hx)
  intro a al au
  obtain ⟨l,h⟩:=coarseBox_guard j
  exact RawPoint.wPoint_sound a (l.trans (by exact_mod_cast al)) ((show a≤(coarseBox j).hi by exact_mod_cast au).trans h)

#print axioms dxRange_sound
#print axioms wRange_sound
end FranklRecovery.RawMonoRange
