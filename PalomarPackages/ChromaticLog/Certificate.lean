module
public import Jet
@[expose] public section
namespace ChromaticLog
open Polynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def witnessJet : Jet ℚ := thetaJet (-1/12:ℚ) 3 31

theorem witnessJet_negative : witnessJet.1 < 0 := by decide +kernel
theorem witnessJet_positive : 0 < witnessJet.1*witnessJet.2.2-witnessJet.2.1^2 := by decide +kernel

theorem witness_real_jet :
    (thetaPoly 3 31).eval (-1/12:ℝ)<0 ∧
    0 < (thetaPoly 3 31).eval (-1/12:ℝ)*(thetaPoly 3 31).derivative.derivative.eval (-1/12:ℝ)
      - ((thetaPoly 3 31).derivative.eval (-1/12:ℝ))^2 := by
  have he := mapJet_theta (Rat.castHom ℝ) (-1/12:ℚ) 3 31
  have hcast : (Rat.castHom ℝ) (-1/12:ℚ)=(-1/12:ℝ) := by norm_num
  rw [hcast,←evalJet_theta] at he
  change mapJet (Rat.castHom ℝ) witnessJet = evalJet (-1/12:ℝ) (thetaPoly 3 31) at he
  have h0 := congrArg Prod.fst he
  have h1 := congrArg (fun j : Jet ℝ=>j.2.1) he
  have h2 := congrArg (fun j : Jet ℝ=>j.2.2) he
  change (witnessJet.1:ℝ)=(thetaPoly 3 31).eval (-1/12) at h0
  change (witnessJet.2.1:ℝ)=(thetaPoly 3 31).derivative.eval (-1/12) at h1
  change (witnessJet.2.2:ℝ)=(thetaPoly 3 31).derivative.derivative.eval (-1/12) at h2
  rw [←h0,←h1,←h2]
  constructor
  · exact_mod_cast witnessJet_negative
  · have hr : (0:ℝ)<((witnessJet.1*witnessJet.2.2-witnessJet.2.1^2:ℚ):ℝ) := Rat.cast_pos.mpr witnessJet_positive
    push_cast at hr
    have hp : ((witnessJet.2.1^2:ℚ):ℝ) = (witnessJet.2.1:ℝ)^2 := (Rat.castHom ℝ).map_pow _ _
    rw [hp] at hr
    exact hr

end ChromaticLog
