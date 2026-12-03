import RecoveredRowCoverage
open Real
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
namespace FranklRecovery.Features

def packedDot (C X:List IntBox):ℤ:=(List.zipWith IntBox.prodMin C X).sum
theorem packedDot_eq (C X:Row):packedDot (List.ofFn C) (List.ofFn X)=dotMin C X:=by
  unfold packedDot dotMin
  congr 1

inductive PackedHull where
  | leaf (r:List IntBox)
  | branch (r:List IntBox) (left right:PackedHull)
  deriving DecidableEq

def HullTree.pack : HullTree→PackedHull
  | .leaf r=>.leaf (List.ofFn r)
  | .branch r L R=>.branch (List.ofFn r) L.pack R.pack

def PackedHull.root : PackedHull→List IntBox
  | .leaf r=>r
  | .branch r _ _=>r

def PackedHull.check (C:List IntBox)(lower:ℤ)(T:PackedHull):Bool:=
  if packedDot C T.root≥lower then true else
    match T with
    | .leaf _=>false
    | .branch _ L R=>L.check C lower && R.check C lower

theorem pack_check_eq (C:Row)(lower:ℤ)(T:HullTree):
    T.pack.check (List.ofFn C) lower=T.check C lower:=by
  induction T with
  | leaf r=>
    simp only [HullTree.pack,PackedHull.check,PackedHull.root,packedDot_eq,HullTree.check,HullTree.root]
    rfl
  | branch r L R ihL ihR=>
    simp only [HullTree.pack,PackedHull.check,PackedHull.root,packedDot_eq,HullTree.check,HullTree.root,ihL,ihR]
    rfl

theorem packed_bound (C:Row)(lower:ℤ)(T:HullTree)(PC:List IntBox)(PT:PackedHull)
    (hC:PC=List.ofFn C)(hT:PT=T.pack)(h:PT.check PC lower=true):
    T.check C lower=true:=by
  rwa [hC,hT,pack_check_eq] at h

#print axioms packed_bound
end FranklRecovery.Features
