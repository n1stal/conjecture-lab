import RecoveredActualCut
import RecoveredTailPositive
open Real
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2400000
namespace FranklRecovery.Features
open Scalar FranklEntropy RecoveredMask Rank
variable {V:Type}[Fintype V]

theorem nativeMu_as_mass {r:ℕ}(P:Law V)(g:V→Fin r→Bool)(i:Fin r):
    nativeMu (push P g) i=(push P (bit g i)).mass false:=by
  unfold nativeMu
  rw [native_mean, push_comp]
  rfl

theorem diagDisplacement {r:ℕ}(P:Law V)(g:V→Fin r→Bool)(i:Fin r)(D:Perturbation):
    (push P (bit g i)).mass false-diagMass (push P g) D i=
      posteriorMoment P (bit g i) (history g i) (fun x=>x-(x^2+(D.f x)^2)):=by
  rw [←nativeFeatureMean_as_moment,←nativeMu_as_mass]
  unfold nativeMu diagMass nativeFeatureMean
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

def fibreCoord {r:ℕ}{C:Type}[Fintype C](P:Law V)(g:V→Fin r→Bool)(tr:V→C)(i:Fin r)(f:ℝ→ℝ):ℝ:=
  ∑c,(push P tr).mass c*
    (((push (givenLaw P tr c) (bit g i)).mass false-m)*
      posteriorMoment (givenLaw P tr c) (bit g i) (history g i) binEntropy+
      (posteriorMoment (givenLaw P tr c) (bit g i) (history g i) f)^2/2)

theorem fibreScore_coords {r:ℕ}{C:Type}[Fintype C](P:Law V)(g:V→Fin r→Bool)(tr:V→C)(f:Fin r→ℝ→ℝ):
    (∑c,(push P tr).mass c*fibreScore (push (givenLaw P tr c) g) f m)=
      ∑i:Fin r,fibreCoord P g tr i (f i):=by
  unfold fibreScore fibreCoord
  simp_rw [nativeMu_as_mass,show ∀(Q:Law V)(i:Fin r), nativeH (push Q g) i =
    nativeFeatureMean (push Q g) i binEntropy from fun _ _=>rfl,nativeFeatureMean_as_moment,Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Held bits have genuinely zero contribution to the local lower score
when the feature vanishes at both deterministic endpoints. -/
theorem held_coord_zero {r:ℕ}{C:Type}[Fintype C](P:Law V)(g:V→Fin r→Bool)(tr:V→C)(i:Fin r)
    (f:ℝ→ℝ)(e:C→Bool)(he:bit g i=e∘tr)(h0:f 0=0)(h1:f 1=0):
    fibreCoord P g tr i f=0:=by
  unfold fibreCoord
  apply Finset.sum_eq_zero
  intro c _
  by_cases hc:(push P tr).mass c=0
  · rw [hc,zero_mul]
  · have det:∀v,(givenLaw P tr c).mass v≠0→bit g i v=(fun _:Fin i.val→Bool=>e c) (history g i v):=by
      intro v hv
      have H:=givenLaw_active_support P tr c hc v hv
      simp [he,Function.comp,H]
    have hH:=posteriorMoment_forced_zero (givenLaw P tr c) (bit g i) (history g i)
      (fun _=>e c) det binEntropy (by simp) (by simp)
    have hF:=posteriorMoment_forced_zero (givenLaw P tr c) (bit g i) (history g i)
      (fun _=>e c) det f h0 h1
    rw [hH,hF]
    ring

theorem unheld_core_coord {r:ℕ}{C:Type}[Fintype C](P:Law V)(g:V→Fin r→Bool)(tr:V→C)(i:Fin r)
    (e:(Fin i.val→Bool)→C)(he:tr=e∘history g i):
    posteriorMoment P (bit g i) tr early+posteriorMoment P (bit g i) (history g i) late+
      (posteriorMoment P (bit g i) (history g i) amp)^2/2≤fibreCoord P g tr i amp:=by
  unfold fibreCoord
  exact prefix_fibre_lower P (bit g i) (history g i) tr e he m early late amp
    (fun R X h0 h1=>early_late_offer R X h0 h1)

def traceIncome {r:ℕ}{C:Type}[Fintype C](P:Law V)(g:V→Fin r→Bool)(tr:V→C)(i:Fin r):ℝ:=
  ∑c,(push P tr).mass c*(push (givenLaw P tr c) (bit g i)).mass false*
    posteriorMoment (givenLaw P tr c) (bit g i) (history g i) binEntropy

theorem unheld_tail_coord {r:ℕ}{C:Type}[Fintype C](P:Law V)(g:V→Fin r→Bool)(tr:V→C)(i:Fin r)
    (e:(Fin i.val→Bool)→C)(he:tr=e∘history g i):
    fibreCoord P g tr i (fun _=>0)=traceIncome P g tr i-
      m*posteriorMoment P (bit g i) (history g i) binEntropy:=by
  unfold fibreCoord traceIncome
  have hz(c:C):posteriorMoment (givenLaw P tr c) (bit g i) (history g i) (fun _=>0)=0:=by
    simp [posteriorMoment]
  simp_rw [hz,zero_pow (by decide:2≠0),zero_div,add_zero,sub_mul,mul_sub,Finset.sum_sub_distrib,←mul_assoc]
  have h:=posteriorMoment_disintegrate_coarse P (bit g i) (history g i) tr e he binEntropy
  have Eq:(∑c,(push P tr).mass c*m*posteriorMoment (givenLaw P tr c) (bit g i) (history g i) binEntropy)=
      m*posteriorMoment P (bit g i) (history g i) binEntropy:=by
    rw [←h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [Eq]

theorem displacement_disintegrate {r:ℕ}{C:Type}[Fintype C](P:Law V)(g:V→Fin r→Bool)(tr:V→C)(i:Fin r)
    (D:Perturbation)(e:(Fin i.val→Bool)→C)(he:tr=e∘history g i):
    (∑c,(push P tr).mass c*((push (givenLaw P tr c) (bit g i)).mass false-
        diagMass (push (givenLaw P tr c) g) D i))=
      posteriorMoment P (bit g i) (history g i) (fun x=>x-(x^2+(D.f x)^2)):=by
  simp_rw [diagDisplacement]
  exact posteriorMoment_disintegrate_coarse P _ _ _ e he _

theorem held_displacement_zero {r:ℕ}{C:Type}[Fintype C](P:Law V)(g:V→Fin r→Bool)(tr:V→C)(i:Fin r)
    (D:Perturbation)(e:C→Bool)(he:bit g i=e∘tr)
    (h0:D.f 0=0)(h1:D.f 1=0):
    (∑c,(push P tr).mass c*((push (givenLaw P tr c) (bit g i)).mass false-
        diagMass (push (givenLaw P tr c) g) D i))=0:=by
  simp_rw [diagDisplacement]
  apply Finset.sum_eq_zero
  intro c _
  by_cases hc:(push P tr).mass c=0
  · rw [hc,zero_mul]
  · have det:∀v,(givenLaw P tr c).mass v≠0→bit g i v=(fun _:Fin i.val→Bool=>e c) (history g i v):=by
      intro v hv
      have H:=givenLaw_active_support P tr c hc v hv
      simp [he,Function.comp,H]
    rw [posteriorMoment_forced_zero _ _ _ (fun _=>e c) det _ (by simp [h0]) (by simp [h1]),mul_zero]

#print axioms fibreScore_coords
#print axioms held_coord_zero
#print axioms unheld_core_coord
#print axioms unheld_tail_coord
#print axioms displacement_disintegrate
end FranklRecovery.Features
