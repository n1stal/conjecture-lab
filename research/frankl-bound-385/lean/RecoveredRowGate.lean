import RecoveredFeatureFast
open Real
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
namespace FranklRecovery.Features
open FranklMaxCert FranklRecovery.Scalar
def smoothPoint (j a:ℕ):ℚ:=
  ((j:ℚ)*192^3+(a:ℚ)^2*(3*192-2*a))/(200*192^3)
def smoothBox (j a b:ℕ):QBox:=⟨smoothPoint j a,smoothPoint j b⟩
def rowGate (j:Fin 200)(a b:ℕ)(R:Row):Bool:=
  match runFast j (smoothBox j.val a b) with
  | none=>false
  | some T=>decide (Row.sub T R)

theorem rowGate_sound (j:Fin 200)(a b:ℕ)(R:Row)(h:rowGate j a b R=true)
    {x:ℝ}(h0:0≤(smoothBox j.val a b).lo)(h1:(smoothBox j.val a b).hi≤1)
    (hx:(smoothBox j.val a b).Mem x)(hj:cell x=j)(hw:0≤W x):
    rowMem R (features x) featureScale:=by
  unfold rowGate at h
  cases e:runFast j (smoothBox j.val a b) with
  | none=>simp [e] at h
  | some T=>
    have H:Row.sub T R:=of_decide_eq_true (by simpa [e] using h)
    rw [runFast_eq] at e
    exact rowMem_of_sub H (runFeature_sound h0 h1 hx hw j hj T e)

#print axioms rowGate_sound
end FranklRecovery.Features
