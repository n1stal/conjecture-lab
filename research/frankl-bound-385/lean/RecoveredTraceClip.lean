import RecoveredProfileBounds
import RecoveredPosteriorMoment
import RecoveredProjectionRanges
import RecoveredWeightedTail
open scoped BigOperators
open Real FranklEntropy
noncomputable section
namespace FranklRecovery.NativeTail
open Scalar Features
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
variable {A U V Ω:Type} [Fintype A] [Fintype U] [Fintype V] [Fintype Ω]

/-- Weighted, fibrewise Cauchy: the square of an average is controlled by the
product of two different average budgets. All zero atom cases are included. -/
theorem factor_cs (P:Law A)(c f g:A→ℝ)
    (hc:∀i,0≤c i)(hf:∀i,0≤f i)(hg:∀i,0≤g i)(hle:∀i,c i^2≤f i*g i):
    (∑i,P.mass i*c i)^2≤(∑i,P.mass i*f i)*(∑i,P.mass i*g i):=by
  let F(i:A):=sqrt (P.mass i*f i)
  let G(i:A):=sqrt (P.mass i*g i)
  have H(i:A):P.mass i*c i≤F i*G i:=by
    dsimp [F,G]
    rw [←sqrt_mul (mul_nonneg (P.nonneg i) (hf i)),
        show P.mass i*f i*(P.mass i*g i)=P.mass i^2*(f i*g i) by ring,
        sqrt_mul (sq_nonneg _),sqrt_sq (P.nonneg i)]
    exact mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le (hle i)) (P.nonneg i)
  have B:=pow_le_pow_left₀ (Finset.sum_nonneg (s:=Finset.univ) (fun i _=>mul_nonneg (P.nonneg i) (hc i)))
    (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>H i)) 2
  have C:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ:Finset A) F G
  have f2(i:A):F i^2=P.mass i*f i:=sq_sqrt (mul_nonneg (P.nonneg i) (hf i))
  have g2(i:A):G i^2=P.mass i*g i:=sq_sqrt (mul_nonneg (P.nonneg i) (hg i))
  simp only [f2,g2] at C
  exact B.trans C

/-- The clipping improvement retains the 1-s+9H/4 factor at every entropy
cut instead of freezing it at its value for a different cut. -/
theorem clipped_factor {c s h:ℝ}(c0:0≤c)(s0:0≤s)(s1:s≤1)(h0:0≤h)
    (cs:c^2≤s*h)(ck:c≤3/2*h): c^2≤(1-s+9/4*h)*(s*h):=by
  by_cases hh:s≤9/4*h
  · exact cs.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (mul_nonneg s0 h0)])
  · have cm:=pow_le_pow_left₀ c0 ck 2
    have b:=mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr s1)) (sub_nonneg.mpr (le_of_not_ge hh))
    nlinarith only [cm,b]

theorem native_clip_fibre (P:Law Ω)(x:Ω→Bool)(u:Ω→U):
    let s:=(push P x).mass false
    let h:=posteriorMoment P x u binEntropy
    let c:=posteriorMoment P x u clipped
    0≤c ∧ 0≤h ∧ c^2≤(1-s+9/4*h)*(s*h):=by
  let R:=push P u
  let a:=localProb P x u
  have a01(i:U):0≤a i ∧ a i≤1:=localProb_bounds P x u i
  have hp(i:U):0≤binEntropy (a i):=binEntropy_nonneg (a01 i).1 (a01 i).2
  have cp(i:U):0≤clipped (a i):=clipped_nonneg (a01 i).1 (a01 i).2
  have c0:0≤posteriorMoment P x u clipped:=Finset.sum_nonneg (fun i _=>mul_nonneg (R.nonneg i) (cp i))
  have h0:0≤posteriorMoment P x u binEntropy:=Finset.sum_nonneg (fun i _=>mul_nonneg (R.nonneg i) (hp i))
  refine ⟨c0,h0,clipped_factor c0 ((push P x).nonneg _) (mass_le_one _ _) h0 ?_ ?_⟩
  · rw [←posteriorMoment_mean P x u]
    apply factor_cs R (clipped∘a) a (binEntropy∘a) cp (fun i=>(a01 i).1) hp
    intro i
    have c1:clipped (a i)≤sqrt (a i*binEntropy (a i)):=min_le_left _ _
    exact (pow_le_pow_left₀ (cp i) c1 2).trans_eq (sq_sqrt (mul_nonneg (a01 i).1 (hp i)))
  · change ∑i,R.mass i*clipped (a i)≤3/2*∑i,R.mass i*binEntropy (a i)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _=>(mul_le_mul_of_nonneg_left
      (show clipped (a i)≤3/2*binEntropy (a i) from min_le_right _ _) (R.nonneg i)).trans_eq (by ring))

def Atrace(P:Law Ω)(x:Ω→Bool)(u:Ω→U)(d:Ω→V):ℝ:=
 ∑v,(push P d).mass v*(push (givenLaw P d v) x).mass false*posteriorMoment (givenLaw P d v) x u binEntropy

theorem trace_clip (P:Law Ω)(x:Ω→Bool)(u:Ω→U)(d:Ω→V)(e:U→V)(he:d=e∘u):
  0≤Atrace P x u d ∧
  (posteriorMoment P x u clipped)^2≤(1-(push P x).mass false+9/4*posteriorMoment P x u binEntropy)*Atrace P x u d:=by
  let R:=push P d
  let L(v:V):=givenLaw P d v
  let s (v:V):=(push (L v) x).mass false
  let h (v:V):=posteriorMoment (L v) x u binEntropy
  let c (v:V):=posteriorMoment (L v) x u clipped
  let M (v:V):=1-s v+9/4*h v
  let G (v:V):=s v*h v
  have F(v:V):0≤c v ∧ 0≤h v ∧ c v^2≤M v*G v:=native_clip_fibre (L v) x u
  have m0(v:V):0≤M v:=by
    have q:=mass_le_one (push (L v) x) false
    change s v≤1 at q
    dsimp [M];linarith only [q,(F v).2.1]
  have g0(v:V):0≤G v:=mul_nonneg ((push (L v) x).nonneg false) (F v).2.1
  have T:=factor_cs R c M G (fun v=>(F v).1) m0 g0 (fun v=>(F v).2.2)
  have E:∑v,R.mass v*c v=posteriorMoment P x u clipped:=posteriorMoment_disintegrate_coarse P x u d e he clipped
  have S:∑v,R.mass v*s v=(push P x).mass false:=by
    have q:=posteriorMoment_disintegrate_coarse P x u d e he id
    simpa only [posteriorMoment_mean] using q
  have H:∑v,R.mass v*h v=posteriorMoment P x u binEntropy:=posteriorMoment_disintegrate_coarse P x u d e he binEntropy
  have N:∑v,R.mass v*M v=1-(push P x).mass false+9/4*posteriorMoment P x u binEntropy:=by
    simp only [M,mul_add,mul_sub,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      mul_left_comm (R.mass _),←Finset.mul_sum,R.total,S,H]
  have Gid:∑v,R.mass v*G v=Atrace P x u d:=by simp [G,Atrace,R,L,s,h,mul_assoc]
  refine ⟨?_,?_⟩
  · rw [←Gid]; exact Finset.sum_nonneg (fun v _=>mul_nonneg (R.nonneg v) (g0 v))
  · rwa [E,N,Gid] at T

#print axioms native_clip_fibre
#print axioms trace_clip
end FranklRecovery.NativeTail
