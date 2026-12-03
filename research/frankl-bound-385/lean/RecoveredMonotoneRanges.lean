import RecoveredShortRowGate
open Real Set FranklMaxCert
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1900000
namespace FranklRecovery.MonoRange
open Scalar IBox Features QBox
inductive Dir where | unknown | up | down deriving DecidableEq
def holds (d:Dir)(F:ℝ→ℝ)(X:QBox):Prop:=
  match d with
  | .unknown=>True
  | .up=>MonotoneOn F (Icc (X.lo:ℝ) (X.hi:ℝ))
  | .down=>AntitoneOn F (Icc (X.lo:ℝ) (X.hi:ℝ))
def signCheck (A:OB)(d:Dir):Bool:=
  match d with
  | .unknown=>true
  | .up=>(match A with | none=>false | some B=>decide (0≤B.lo))
  | .down=>(match A with | none=>false | some B=>decide (B.hi≤0))

theorem derive_sign {F G:ℝ→ℝ}(X:QBox)(A:OB)(d:Dir)
    (lo:0<X.lo)(hi:X.hi<1)
    (der:∀x,X.Mem x→HasDerivAt F (G x) x)
    (hs:∀x,X.Mem x→Sound A (G x))(hc:signCheck A d=true):
    holds d F X:=by
  have hcF:ContinuousOn F (Icc (X.lo:ℝ) (X.hi:ℝ)):=fun x hx=>(der x hx).continuousAt.continuousWithinAt
  cases d with
  | unknown=>trivial
  | up=>
    unfold signCheck at hc
    cases e:A with
    | none=>simp [e] at hc
    | some B=>
      have hb:0≤B.lo:=of_decide_eq_true (by simpa [e] using hc)
      change MonotoneOn F (Icc (X.lo:ℝ) (X.hi:ℝ))
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcF
      · intro x hx;exact (der x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have h:=interior_subset hx
        rw [(der x h).deriv]
        exact (show (0:ℝ)≤B.lo by exact_mod_cast hb).trans ((hs x h B e).1)
  | down=>
    unfold signCheck at hc
    cases e:A with
    | none=>simp [e] at hc
    | some B=>
      have hb:B.hi≤0:=of_decide_eq_true (by simpa [e] using hc)
      change AntitoneOn F (Icc (X.lo:ℝ) (X.hi:ℝ))
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcF
      · intro x hx;exact (der x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have h:=interior_subset hx
        rw [(der x h).deriv]
        exact ((hs x h B e).2).trans (show (B.hi:ℝ)≤0 by exact_mod_cast hb)

structure Flags where
  dx:Dir
  w:Dir

def coarseCheck (j:Fin 200)(F:Flags):Bool:=
  (if F.dx=.unknown ∧ F.w=.unknown then true else
      decide (0<(coarseBox j).lo ∧ (coarseBox j).hi<1)) &&
    signCheck (ShortIBox.dSlope (coarseBox j)) F.dx &&
    signCheck (ShortIBox.wSl (coarseBox j)) F.w

def wDeriv(x:ℝ):ℝ:=q*((log (1-u x)-log (u x))*(2*x*(1+tau*(1-x)*(1-2*x))))-diagSlope x

theorem coarse_sound (j:Fin 200)(F:Flags)(h:coarseCheck j F=true):
    holds F.dx DX (coarseBox j) ∧ holds F.w W (coarseBox j):=by
  unfold coarseCheck at h
  simp only [Bool.and_eq_true] at h
  by_cases hh:F.dx=.unknown ∧ F.w=.unknown
  · simp [hh.1,hh.2,holds]
  have hreg:0<(coarseBox j).lo ∧ (coarseBox j).hi<1:=of_decide_eq_true (by simpa [hh] using h.1.1)
  have h0:0≤(coarseBox j).lo:=hreg.1.le
  have h1:(coarseBox j).hi≤1:=hreg.2.le
  have in0:{x:ℝ}→(coarseBox j).Mem x→0<x ∧ x<1:=fun hx=>
    ⟨lt_of_lt_of_le (by exact_mod_cast hreg.1) hx.1,lt_of_le_of_lt hx.2 (by exact_mod_cast hreg.2)⟩
  refine ⟨derive_sign _ _ F.dx hreg.1 hreg.2
       (fun x hx=>DX_deriv (in0 hx).1 (in0 hx).2)
       (fun x hx=>ShortIBox.dx_slope hx) h.1.2,?_⟩
  exact derive_sign _ _ F.w hreg.1 hreg.2
    (fun x hx=>W_deriv (in0 hx).1 (in0 hx).2)
    (fun x hx=>ShortIBox.wslope h0 h1 hx) h.2

def xSub (X C:QBox):Prop:=C.lo≤X.lo ∧ X.hi≤C.hi
instance(X C:QBox):Decidable (xSub X C):=by unfold xSub;infer_instance

def endHull (d:Dir)(X:QBox)(F:ℚ→OB)(fallback:OB):OB:=
  match d with
  | .unknown=>fallback
  | .up=>do
       let A←F X.lo
       let B←F X.hi
       pure ⟨A.lo,B.hi⟩
  | .down=>do
       let A←F X.lo
       let B←F X.hi
       pure ⟨B.lo,A.hi⟩
theorem hull_sound {d:Dir}{X C:QBox}{F:ℝ→ℝ}{f:ℚ→OB}{fb:OB}{x:ℝ}
    (xsub:xSub X C)(hx:X.Mem x)(hm:holds d F C)
    (hs:∀a:ℚ,(C.lo:ℝ)≤a→(a:ℝ)≤C.hi→Sound (f a) (F a))
    (hf:Sound fb (F x)):Sound (endHull d X f fb) (F x):=by
  have clo:(C.lo:ℝ)≤X.lo:=by exact_mod_cast xsub.1
  have chi:(X.hi:ℝ)≤C.hi:=by exact_mod_cast xsub.2
  have xC:x∈Icc (C.lo:ℝ) (C.hi:ℝ):=⟨clo.trans hx.1,hx.2.trans chi⟩
  have lC:(X.lo:ℝ)∈Icc (C.lo:ℝ) (C.hi:ℝ):=⟨clo,hx.1.trans (hx.2.trans chi)⟩
  have hC:(X.hi:ℝ)∈Icc (C.lo:ℝ) (C.hi:ℝ):=⟨clo.trans (hx.1.trans hx.2),chi⟩
  cases d with
  | unknown=>exact hf
  | up=>
    change MonotoneOn F (Icc (C.lo:ℝ) (C.hi:ℝ)) at hm
    intro Y h
    unfold endHull at h
    cases e:f X.lo with
    | none=>simp [e] at h
    | some L=>
      cases z:f X.hi with
      | none=>simp [e,z] at h
      | some U=>
        simp [e,z] at h
        subst Y
        exact ⟨(hs _ lC.1 lC.2 L e).1.trans (hm lC xC hx.1),
          (hm xC hC hx.2).trans (hs _ hC.1 hC.2 U z).2⟩
  | down=>
    change AntitoneOn F (Icc (C.lo:ℝ) (C.hi:ℝ)) at hm
    intro Y h
    unfold endHull at h
    cases e:f X.lo with
    | none=>simp [e] at h
    | some L=>
      cases z:f X.hi with
      | none=>simp [e,z] at h
      | some U=>
        simp [e,z] at h
        subst Y
        exact ⟨(hs _ hC.1 hC.2 U z).1.trans (hm xC hC hx.2),
          (hm lC xC hx.1).trans (hs _ lC.1 lC.2 L e).2⟩

def dxPoint (a:ℚ):OB:=ShortIBox.dxD (exactQ a)
theorem dxPoint_sound (a:ℚ)(h0:0≤a)(h1:a≤1):Sound (dxPoint a) (DX a):=
  ShortIBox.dx_direct h0 h1 (mem_exactQ a)
def wPoint (a:ℚ):OB:=sub (scale qi (ShortIBox.ent (v (ur (exactQ a))))) (dxPoint a)
theorem wPoint_sound (a:ℚ)(h0:0≤a)(h1:a≤1):Sound (wPoint a) (W a):=by
  simpa [wPoint,W,qi_cast] using ssub (sscale qi (ShortIBox.sent (sur (mem_exactQ a) h0 h1)))
    (dxPoint_sound a h0 h1)
def dxRange (D:Dir)(X:QBox):OB:=endHull D X dxPoint (ShortIBox.dx X)
def wRange (D:Dir)(X:QBox):OB:=endHull D X wPoint (ShortIBox.wRaw X)

theorem dxRange_sound (j:Fin 200)(F:Flags)(hv:coarseCheck j F=true)
    {X:QBox}{x:ℝ}(hsub:xSub X (coarseBox j))(hx:X.Mem x)(h0:0≤X.lo)(h1:X.hi≤1):
    Sound (dxRange F.dx X) (DX x):=by
  apply hull_sound (C:=coarseBox j) hsub hx (coarse_sound j F hv).1 _ (ShortIBox.sdx h0 h1 hx)
  intro a al au
  obtain ⟨l,h⟩:=coarseBox_guard j
  exact dxPoint_sound a (l.trans (by exact_mod_cast al)) ((show a≤(coarseBox j).hi by exact_mod_cast au).trans h)
theorem wRange_sound (j:Fin 200)(F:Flags)(hv:coarseCheck j F=true)
    {X:QBox}{x:ℝ}(hsub:xSub X (coarseBox j))(hx:X.Mem x)(h0:0≤X.lo)(h1:X.hi≤1):
    Sound (wRange F.w X) (W x):=by
  apply hull_sound (C:=coarseBox j) hsub hx (coarse_sound j F hv).2 _ (ShortIBox.swRaw h0 h1 hx)
  intro a al au
  obtain ⟨l,h⟩:=coarseBox_guard j
  exact wPoint_sound a (l.trans (by exact_mod_cast al)) ((show a≤(coarseBox j).hi by exact_mod_cast au).trans h)

#print axioms coarse_sound
#print axioms dxRange_sound
#print axioms wRange_sound
end FranklRecovery.MonoRange
