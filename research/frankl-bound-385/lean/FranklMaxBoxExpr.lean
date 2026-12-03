import FranklMaxIntervalArithmetic
namespace FranklMaxCert
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

/-- Sign-correct integer estimate of a binary exponent. Soundness checks its proposal,
not the estimator, before accepting any logarithm. -/
def expGuess (q:ℚ):ℤ:=
  let e:ℤ:=(q.num.natAbs.log2:ℤ)-(q.den.log2:ℤ)
  if q < (2:ℚ)^e then e-1 else e

inductive BoxExpr where
 | var (i:ℕ)
 | lit (v:ℚ)
 | plus (a b:BoxExpr)
 | neg (a:BoxExpr)
 | times (a b:BoxExpr)
 | square (a:BoxExpr)
 | inv (a:BoxExpr)
 | log (a:BoxExpr)
 deriving Repr

namespace BoxExpr
noncomputable def val (x:ℕ→ℝ) : BoxExpr→ℝ
  | var i => x i
  | lit q => q
  | plus a b => a.val x+b.val x
  | neg a => -a.val x
  | times a b => a.val x*b.val x
  | square a => (a.val x)^2
  | inv a => (a.val x)⁻¹
  | log a => Real.log (a.val x)

/-- All accepted domains, binary exponent choices and outward roundings are checked in ℚ. -/
def run (D n:ℕ) (X:ℕ→QBox): BoxExpr→Option QBox
  | var i => some (X i)
  | lit q => some (QBox.exactQ q)
  | plus a b => do
      let x←a.run D n X;let y←b.run D n X;pure (QBox.snap D (QBox.plus x y))
  | neg a => do let x←a.run D n X;pure (QBox.negQ x)
  | times a b => do
      let x←a.run D n X;let y←b.run D n X;pure (QBox.snap D (QBox.times x y))
  | square a => do let x←a.run D n X; pure (QBox.snap D (QBox.sqQ x))
  | inv a => do
      let x←a.run D n X
      if 0<x.lo ∨ x.hi<0 then some (QBox.snap D (QBox.invQ x)) else none
  | log a => do
      let x←a.run D n X
      let u:=expGuess x.lo;let v:=expGuess x.hi
      if 0<x.lo ∧ 1≤x.lo/(2:ℚ)^u ∧ 1≤x.hi/(2:ℚ)^v then
        some (QBox.snap D (QBox.logQ n x u v)) else none

theorem run_sound {D:ℕ} (hD:0<D) (n:ℕ) {X:ℕ→QBox} {x:ℕ→ℝ} (hx:∀i,(X i).Mem (x i))
    (E:BoxExpr) (Y:QBox) (h:E.run D n X=some Y): Y.Mem (E.val x):=by
  induction E generalizing Y with
  | var i => simp [run] at h; subst Y; exact hx i
  | lit q => simp [run] at h; subst Y; exact QBox.mem_exactQ q
  | plus a b ha hb =>
    cases hua:a.run D n X with
    | none => simp [run,hua] at h
    | some u =>
      cases hvb:b.run D n X with
      | none => simp [run,hua,hvb] at h
      | some v =>
        simp [run,hua,hvb] at h;subst Y
        exact QBox.mem_snap (QBox.mem_plus (ha u hua) (hb v hvb)) hD
  | neg a ha =>
    cases hua:a.run D n X with
    | none=>simp [run,hua] at h
    | some u=>simp [run,hua] at h;subst Y;exact QBox.mem_negQ (ha u hua)
  | times a b ha hb =>
    cases hua:a.run D n X with
    | none=>simp [run,hua] at h
    | some u=>
      cases hvb:b.run D n X with
      | none=>simp [run,hua,hvb] at h
      | some v=>simp [run,hua,hvb] at h;subst Y;exact QBox.mem_snap (QBox.mem_times (ha u hua) (hb v hvb)) hD
  | square a ha =>
    cases hua:a.run D n X with
    | none=>simp [run,hua] at h
    | some u=>simp [run,hua] at h;subst Y;exact QBox.mem_snap (QBox.mem_sqQ (ha u hua)) hD
  | inv a ha =>
    cases hua:a.run D n X with
    | none=>simp [run,hua] at h
    | some u=>
      by_cases hz:0<u.lo ∨ u.hi<0
      · simp [run,hua,hz] at h;subst Y;exact QBox.mem_snap (QBox.mem_invQ (ha u hua) hz) hD
      · simp [run,hua,hz] at h
  | log a ha =>
    cases hua:a.run D n X with
    | none=>simp [run,hua] at h
    | some u=>
      by_cases hz:0<u.lo ∧ 1≤u.lo/(2:ℚ)^expGuess u.lo ∧ 1≤u.hi/(2:ℚ)^expGuess u.hi
      · simp [run,hua,hz] at h;subst Y
        exact QBox.mem_snap (QBox.mem_logQ (ha u hua) n _ _ hz.1 hz.2.1 hz.2.2) hD
      · simp [run,hua,hz] at h

#print axioms run_sound
end BoxExpr
end FranklMaxCert
