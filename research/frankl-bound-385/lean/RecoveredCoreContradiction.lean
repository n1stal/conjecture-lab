import RecoveredActualIntegral
import RecoveredCoreOneSided
import RecoveredPhysicalTailClosed
import RecoveredPriceIntegral
import RecoveredNoEmptyCore
open Real Set MeasureTheory
open scoped BigOperators Interval
noncomputable section
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace FranklRecovery.Features
open Rank Scalar FranklEntropy Native Verified
variable {V:Type}[Fintype V][Nonempty V]

def ScalarWitness:Prop:=
  ∀(j:Fin 24)(k:Fin 23)(y:ℝ),0≤y→y≤1→
      (rowLowersData j k:ℝ)/(dotScale:ℝ)≤
        ∑i,(planesData j k).toReal.coeff (epData j).toReal i*features y i

def KnotWitness:Prop:=∀s t:ℝ,0≤s→s≤1→0≤t→t≤1→
    Q*T s*T t≤q*binEntropy (adaptiveZero DKnot s t)
def ArcWitness:Prop:=∀s t:ℝ,0≤s→s≤1→0≤t→t≤1→
    entropyDefect s t+amp s*amp t-1/1250≤q*binEntropy (adaptiveZero DArc s t)
def EntropyWitness:Prop:=∀y:ℝ,0≤y→y≤1→binEntropy y≤4/5*ph y+27/400

theorem actual_profile_freq {r:ℕ}(P:Law V)(g:V→Fin r→Bool)(i:Fin r):
    (nativeProfile (push P g) i).s=(push P (bit g i)).mass false:=by
  rw [nativeProfile_s,nativeMu_as_mass]

theorem actual_profile_du {r:ℕ}(P:Law V)(g:V→Fin r→Bool)(i:Fin r):
    0≤(nativeProfile (push P g) i).du:=by
  rw [nativeProfile_push_eq]
  unfold actualProfile expect
  exact Finset.sum_nonneg (fun a _=>mul_nonneg ((push P (history g i)).nonneg a)
    (mul_nonneg (localProb_bounds P (bit g i) (history g i) a).1
      (sub_nonneg.mpr (localProb_bounds P (bit g i) (history g i) a).2)))
theorem actual_profile_kv {r:ℕ}(P:Law V)(g:V→Fin r→Bool)(i:Fin r):
    0≤(nativeProfile (push P g) i).kv:=by
  rw [nativeProfile_push_eq]
  unfold actualProfile expect
  exact Finset.sum_nonneg (fun a _=>mul_nonneg ((push P (history g i)).nonneg a)
    (karc_nonneg (localProb_bounds P (bit g i) (history g i) a).1
      (localProb_bounds P (bit g i) (history g i) a).2))
theorem tailAvg_nonneg {n r:ℕ}(P:Law V)(read:V→Fin n→Bool)(tail:V→Fin r→Bool):
    0≤tailAvg P read tail:=by
  unfold tailAvg oavg
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro σ _
  apply Finset.sum_nonneg
  intro j _
  apply div_nonneg _ (by norm_num)
  unfold tailProfile
  rw [nativeProfile_push_eq]
  unfold actualProfile expect
  exact Finset.sum_nonneg (fun a _=>mul_nonneg ((push P (history (fullOrder read tail σ) (j.natAdd n))).nonneg a)
    (binEntropy_nonneg (localProb_bounds P (bit (fullOrder read tail σ) (j.natAdd n)) (history (fullOrder read tail σ) (j.natAdd n)) a).1
      (localProb_bounds P (bit (fullOrder read tail σ) (j.natAdd n)) (history (fullOrder read tail σ) (j.natAdd n)) a).2))

theorem core_contradiction {r:ℕ}(n:ℕ)(read:V→Fin (n+1)→Bool)(tail:V→Fin r→Bool)
    (hg:Function.Injective (fullOrder read tail (Equiv.refl _)))(join:V→V→V)
    (hj:∀u v i,read (join u v) i=(read u i||read v i))
    (htj:∀u v i,tail (join u v) i=(tail u i||tail v i))
    (hs:∀j:Fin (n+1),s0-eps≤(push (uniformLaw V) (bit read j)).mass false)
    (hts:∀j:Fin r,s0-eps≤(push (uniformLaw V) (bit tail j)).mass false)
    (hCore:∀σ:Equiv.Perm (Fin (n+1)),∀j:Fin (n+1),z0≤(coreProfile (uniformLaw V) read tail σ j).e)
    (hTail:∀σ:Equiv.Perm (Fin (n+1)),∀j:Fin r,(tailProfile (uniformLaw V) read tail σ j).e≤z0)
    (hS:ScalarWitness)(hB:EntropyWitness)(hK:KnotWitness)(hA:ArcWitness)
    (hM:∀i:Fin 14,MonotoneOn (rD n ((rankScoresOf (coreProfile (uniformLaw V) read tail)).probe i)) (Icc 0 1)):False:=by
  let P:=uniformLaw V
  let X:=coreProfile P read tail
  let S:=rankScoresOf X
  have Hlow:∀σ k j,endpointFloor j≤(epData j).toReal.score (X σ k):=by
    intro σ k j
    let i:=k.castAdd r
    let g:=fullOrder read tail σ
    have hfreq:s0-eps≤(X σ k).s:=by
      change s0-eps≤(nativeProfile (push P g) i).s
      rw [actual_profile_freq]
      have H:bit g i=bit read (σ k):=funext (fun v=>by simp [g,i,bit])
      rw [H]
      exact hs _
    have ent:z0≤(X σ k).e:=hCore σ k
    have eq:X σ k=actualProfile (push P (history g i)) (localProb P (bit g i) (history g i)):=nativeProfile_push_eq P g i
    rw [eq] at hfreq ent ⊢
    exact all_core_endpoint_onesided hS
      (fun y h0 h1=>native_DX_factor h0 h1 (nonnegative_W y h0 h1))
      (fun y h0 h1=>(d_bounds h0 h1 (nonnegative_W y h0 h1)).1)
      (fun y h0 h1=>(d_bounds h0 h1 (nonnegative_W y h0 h1)).2.1)
      hB _ _ (fun a=>(localProb_bounds P (bit g i) (history g i) a).1)
      (fun a=>(localProb_bounds P (bit g i) (history g i) a).2) hfreq ent j
  have lower:=rawIntegral_lower X
    (fun σ k=>actual_profile_du P (fullOrder read tail σ) (k.castAdd r))
    (fun σ k=>actual_profile_kv P (fullOrder read tail σ) (k.castAdd r)) Hlow
  have flow:=integrated_flow_nonpos (fun i=>rD n (S.probe i)) (fun i=>rD_cont _ _) hM
  have flow':pieceInt (fun j t=>∑i,(cells j).flow i*rD n (S.probe i) t)≤0:=flow
  have sym:=rawPhys_integral S
  have htAvg:=tailAvg_nonneg P read tail
  let loss:ℝ:=(mu+1/2)*(1/1250)*(n+1:ℕ)
  have upper_point(j:Fin 12)(t:ℝ)(ht:t∈Icc (cells j).a (cells j).b):
      S.physical j t≤(cells j).f*loss:=by
    obtain ⟨hf,hu,hv,ha,hb,hstart⟩:=cells_basic j
    rw [rankScoresPhysical]
    rcases hstart with hz|hpos
    · simp [hz]
    · have t0:0<t:=hpos.trans_le ht.1
      have t1:t≤1:=by
        have B:(cells j).b≤1:=by
          rw [hb]
          have E:(j.val:ℝ)≤11:=by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
          linarith
        exact ht.2.trans B
      have H:=core_physical_upper n read tail hg join hj htj (1/1250) t (cells j).bu (cells j).bv t0 t1 hu hv (by norm_num)
        native_base_dom hK hA
        (fun k σ l=>actual_mask_tail P read tail k.val (Nat.le_of_lt_succ k.isLt) σ hts (hTail σ) l)
      dsimp only at H
      have E:corePhysicalAt n P read tail t (cells j).bu (cells j).bv≤loss:=by
        unfold loss
        linarith only [H,htAvg]
      exact mul_le_mul_of_nonneg_left E hf
  have int_upper:pieceInt S.physical≤loss:=by
    have H(j:Fin 12):
        (∫t in (cells j).a..(cells j).b,S.physical j t)≤
        ∫t in (cells j).a..(cells j).b,(cells j).f*loss:=by
      have c:Continuous (S.physical j):=continuous_finsetSum _ (fun i _=>physParts_cont S i j)
      exact intervalIntegral.integral_mono_on (cells_ab j).le (c.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (upper_point j)
    have R:pieceInt S.physical≤pieceInt (fun j _=>(cells j).f*loss):=
      Finset.sum_le_sum (fun j _=>H j)
    rwa [pieceInt_density_mul] at R
  have hnum:mu+1/2<(5:ℝ):=by norm_num [mu]
  have hL:loss<((544/100000:ℝ)-1/1000000)*(n+1:ℕ):=by
    unfold loss
    have hp:(0:ℝ)<(n+1:ℕ):=by positivity
    apply mul_lt_mul_of_pos_right _ hp
    linarith only [hnum]
  have hR:((544/100000:ℝ)-1/1000000)*(n+1:ℕ)<pieceInt S.raw:=by
    have H:=mul_lt_mul_of_pos_left endpointFloor_total (show (0:ℝ)<(n+1:ℕ) by positivity)
    linarith only [H,lower]
  linarith only [sym,flow',int_upper,hL,hR]

#print axioms core_contradiction
end FranklRecovery.Features
