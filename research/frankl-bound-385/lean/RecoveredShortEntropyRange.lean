import RecoveredRationalScalar
import RecoveredShortLog
import FranklMaxSqrtBox
noncomputable section
open Real Set
namespace FranklRecovery.ShortBounds
open FranklMaxCert QBox
set_option linter.unusedSimpArgs false

/-- Directed entropy enclosure from its endpoint values and unimodality. -/
def hr (A:QBox):Option QBox := do
  let l ← ShortLog.hX A.lo
  let h ← ShortLog.hX A.hi
  let L ← ShortLog.logX 2
  pure ⟨min l.lo h.lo, if A.hi≤1/2 then h.hi else if 1/2≤A.lo then l.hi else L.hi⟩

theorem hr_sound {A H:QBox}{x:ℝ}(h0:0≤A.lo)(h1:A.hi≤1)(hx:A.Mem x)(h:hr A=some H):
    H.Mem (binEntropy x):=by
  unfold hr at h
  cases hl:ShortLog.hX A.lo with
  | none => simp [hl] at h
  | some l =>
    cases hu:ShortLog.hX A.hi with
    | none => simp [hl,hu] at h
    | some u =>
      cases hL:ShortLog.logX 2 with
      | none=>simp [hl,hu,hL] at h
      | some L =>
        simp [hl,hu,hL] at h
        subst H
        have a:=ShortLog.hX_sound hl
        have b:=ShortLog.hX_sound hu
        have l0:(0:ℝ)≤A.lo:=by exact_mod_cast h0
        have h1R:(A.hi:ℝ)≤1:=by exact_mod_cast h1
        have x0:=l0.trans hx.1
        have x1:=hx.2.trans h1R
        have hlow:((min l.lo u.lo:ℚ):ℝ)≤binEntropy x:=by
          rw [Rat.cast_min]
          rcases le_total x ((2:ℝ)⁻¹) with z|z
          · exact (min_le_left _ _).trans (a.1.trans (binEntropy_strictMonoOn.monotoneOn
              ⟨l0,hx.1.trans z⟩ ⟨x0,z⟩ hx.1))
          · exact (min_le_right _ _).trans (b.1.trans (binEntropy_strictAntiOn.antitoneOn
              ⟨z,x1⟩ ⟨z.trans hx.2,h1R⟩ hx.2))
        refine ⟨hlow,?_⟩
        by_cases h2:A.hi≤(2:ℚ)⁻¹
        · simp only [h2,ite_true]
          have c:(A.hi:ℝ)≤(2:ℝ)⁻¹:=by simpa only [Rat.cast_inv,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h2
          exact (binEntropy_strictMonoOn.monotoneOn ⟨x0,hx.2.trans c⟩ ⟨x0.trans hx.2,c⟩ hx.2).trans b.2
        · simp only [h2,ite_false]
          by_cases h3:(2:ℚ)⁻¹≤A.lo
          · simp only [h3,ite_true]
            have c:(2:ℝ)⁻¹≤A.lo:=by simpa only [Rat.cast_inv,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h3
            exact (binEntropy_strictAntiOn.antitoneOn ⟨c,hx.1.trans x1⟩ ⟨c.trans hx.1,x1⟩ hx.1).trans a.2
          · simp only [h3,ite_false]
            exact binEntropy_le_log_two.trans (by simpa using (ShortLog.logX_sound hL).2)

/-- The enclosure of a log over a positive interval only needs its endpoint logs. -/
def lr (A:QBox):Option QBox := do
  let l←ShortLog.logX A.lo
  let h←ShortLog.logX A.hi
  pure ⟨l.lo,h.hi⟩
theorem lr_sound {A B:QBox}{x:ℝ} (h0:0<A.lo)(hx:A.Mem x)(h:lr A=some B):
    B.Mem (Real.log x):=by
  unfold lr at h
  cases hl:ShortLog.logX A.lo with
  | none => simp [hl] at h
  | some l =>
    cases hu:ShortLog.logX A.hi with
    | none=>simp [hl,hu] at h
    | some u=>
      simp [hl,hu] at h
      subst B
      have l0:(0:ℝ)<A.lo:=by exact_mod_cast h0
      exact ⟨(ShortLog.logX_sound hl).1.trans (Real.log_le_log l0 hx.1),
        (Real.log_le_log (l0.trans_le hx.1) hx.2).trans (ShortLog.logX_sound hu).2⟩

#print axioms hr_sound
#print axioms lr_sound
end FranklRecovery.ShortBounds

