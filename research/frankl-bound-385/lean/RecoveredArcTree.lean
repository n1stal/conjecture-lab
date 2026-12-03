import RecoveredArcInterval
import RecoveredIntervalChain
noncomputable section
open Real Set FranklMaxCert FranklEntropy
namespace FranklRecovery.ArcBox
open Scalar IBox QBox
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
def Bound(x y:ℝ):Prop:=entropyDefect x y+amp x*amp y≤q*binEntropy (x*y+fArc x*fArc y)+1/1250
theorem bound_swap (x y:ℝ):Bound x y↔Bound y x:=by
  simp only [Bound,entropyDefect,add_comm, mul_comm]
theorem base_bound {x y:ℝ}(x0:0≤x)(x1:x≤1)(y0:0≤y)(y1:y≤1)(wx:0≤W x)(wy:0≤W y)
    (bx:regime x=.base)(byy:regime y=.base):Bound x y:=by
  unfold Bound
  linarith only [Dxy_bound x0 x1 y0 y1,pure_base x0 x1 y0 y1 wx wy bx byy]

def Region(X Y:QBox)(i j:Regime):Prop:=
  ∀x y:ℝ,X.Mem x→Y.Mem y→ regime x=i→ regime y=j→0≤W x→0≤W y→Bound x y

def guard(X Y:QBox)(i j:Regime):Bool:=decide (0≤X.lo ∧ X.hi≤1 ∧ 0≤Y.lo ∧ Y.hi≤1) && arcTest X Y i j
theorem guard_sound {X Y:QBox}{i j:Regime}(z:guard X Y i j=true):Region X Y i j:=by
  simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at z
  intro x y hx hy rx ry wx wy
  exact arcTest_sound hx hy z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 wx wy (by rw [rx,ry]; exact z.2)

def left (X:QBox):QBox:=⟨X.lo,mid X⟩
def right (X:QBox):QBox:=⟨mid X,X.hi⟩
theorem split_x {X Y:QBox}{i j:Regime}(a:Region (left X) Y i j)(b:Region (right X) Y i j):Region X Y i j:=by
  intro x y hx hy rx ry wx wy
  rcases le_total x (mid X:ℝ) with l|r
  · exact a _ _ ⟨hx.1,l⟩ hy rx ry wx wy
  · exact b _ _ ⟨r,hx.2⟩ hy rx ry wx wy
theorem split_y {X Y:QBox}{i j:Regime}(a:Region X (left Y) i j)(b:Region X (right Y) i j):Region X Y i j:=by
  intro x y hx hy rx ry wx wy
  rcases le_total y (mid Y:ℝ) with l|r
  · exact a _ _ hx ⟨hy.1,l⟩ rx ry wx wy
  · exact b _ _ hx ⟨r,hy.2⟩ rx ry wx wy

def deepen (i j:Regime):ℕ→QBox→QBox→Bool
  | 0,X,Y=>guard X Y i j
  | n+1,X,Y=>if guard X Y i j then true else
      if Y.hi-Y.lo≤X.hi-X.lo then deepen i j n (left X) Y && deepen i j n (right X) Y
      else deepen i j n X (left Y) && deepen i j n X (right Y)
theorem deep_sound (i j:Regime)(n:ℕ)(X Y:QBox)(h:deepen i j n X Y=true):Region X Y i j:=by
  induction n generalizing X Y with
  | zero=>exact guard_sound h
  | succ n ih=>
    simp only [deepen] at h
    split at h
    next hh=>exact guard_sound hh
    next _=>
      split at h
      next=>simp only [Bool.and_eq_true] at h;exact split_x (ih _ _ h.1) (ih _ _ h.2)
      next=>simp only [Bool.and_eq_true] at h;exact split_y (ih _ _ h.1) (ih _ _ h.2)

inductive Tree where | tip | l (p q:Tree) | r (p q:Tree) deriving Repr
def checkTree(n:ℕ)(i j:Regime):Tree→QBox→QBox→Bool
  | .tip,X,Y=>deepen i j n X Y
  | .l p q,X,Y=>checkTree n i j p (left X) Y && checkTree n i j q (right X) Y
  | .r p q,X,Y=>checkTree n i j p X (left Y) && checkTree n i j q X (right Y)
theorem tree_sound (n:ℕ)(i j:Regime)(t:Tree)(X Y:QBox)(h:checkTree n i j t X Y=true):Region X Y i j:=by
  induction t generalizing X Y with
  | tip=>exact deep_sound _ _ _ _ _ h
  | l p q hp hq=>
    simp only [checkTree,Bool.and_eq_true] at h
    exact split_x (hp _ _ h.1) (hq _ _ h.2)
  | r p q hp hq=>
    simp only [checkTree,Bool.and_eq_true] at h
    exact split_y (hp _ _ h.1) (hq _ _ h.2)
#print axioms tree_sound
end FranklRecovery.ArcBox
