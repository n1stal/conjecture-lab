import RecoveredCutAverage
open Real Set
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3500000
namespace FranklRecovery.Features
open FranklEntropy RecoveredMask Rank Scalar Native
variable {V:Type}[Fintype V][Nonempty V]

/-- At its very first unheld slot, the mask trace is an injective
coding of the earlier native core bits. -/
theorem next_mask_moment {n r:ℕ}(P:Law V)(read:V→Fin n→Bool)(tail:V→Fin r→Bool)
    (σ:Equiv.Perm (Fin n))(j:Fin n)(f:ℝ→ℝ):
    maskMoment P read f (maskAt n j.val σ) (σ j)=
      nativeFeatureMean (push P (fullOrder read tail σ)) (j.castAdd r) f:=by
  let i:=j.castAdd r
  let g:=fullOrder read tail σ
  let e:=traceFromHistory j.val σ i (show j.val ≤ i.val from le_rfl)
  have he:traceView read (maskAt n j.val σ)=e∘history g i:=
    trace_coarse read tail σ j.val i le_rfl
  have einj:Function.Injective e:=by
    intro a b h
    funext l
    let k:Fin n:=⟨l.val,lt_trans l.isLt j.isLt⟩
    have H:=congrFun h (σ k)
    unfold e traceFromHistory at H
    simp only [σ.symm_apply_apply] at H
    have hk : k.val < j.val := l.isLt
    simp only [hk,dite_eq_left] at H
    exact H
  have hb:bit read (σ j)=bit g i:=funext (fun v=>by simp [bit,g,i])
  unfold maskMoment
  rw [hb,he,posteriorMoment_injective_signal P _ _ e einj,←nativeFeatureMean_as_moment]

def coreBaseAvg {n r:ℕ}(P:Law V)(read:V→Fin n→Bool)(tail:V→Fin r→Bool):ℝ:=
  oavg n (fun σ=>∑j:Fin n,(coreProfile P read tail σ j).base)
def tailAvg {n r:ℕ}(P:Law V)(read:V→Fin n→Bool)(tail:V→Fin r→Bool):ℝ:=
  oavg n (fun σ=>∑j:Fin r,(tailProfile P read tail σ j).e/25000)

def coreRank {n r:ℕ}(P:Law V)(read:V→Fin n→Bool)(tail:V→Fin r→Bool)
    (f:Profile→ℝ)(j:Fin n):ℝ:=
  oavg n (fun σ=>f (coreProfile P read tail σ j))

def corePhysicalAt {r:ℕ}(n:ℕ)(P:Law V)(read:V→Fin (n+1)→Bool)(tail:V→Fin r→Bool)
    (t bU bV:ℝ):ℝ:=
  coreBaseAvg P read tail
  +(1-t)*(∑j:Fin (n+1),dens n j t*coreRank P read tail Profile.early j)
  +(∑j:Fin (n+1),surv n j t*coreRank P read tail (fun X=>X.late+X.amp^2/2) j)
  +2*t*bU*(1-t)*(∑j:Fin (n+1),dens n j t*coreRank P read tail Profile.du j)
  +2*q*t*bV*(∑j:Fin (n+1),surv n j t*coreRank P read tail Profile.kv j)
  -(n+1:ℕ)*t*(1-t)*(bU^2+q*bV^2)

theorem core_physical_upper {r:ℕ}(n:ℕ)(read:V→Fin (n+1)→Bool)(tail:V→Fin r→Bool)
    (hg:Function.Injective (fullOrder read tail (Equiv.refl _)))(join:V→V→V)
    (hj:∀u v i,read (join u v) i=(read u i||read v i))
    (htj:∀u v i,tail (join u v) i=(tail u i||tail v i))
    (delta t bu bv:ℝ)(t0:0<t)(t1:t≤1)(hu:0≤bu)(hv:0≤bv)(d0:0≤delta)
    (hBase:∀s t:ℝ,0≤s→s≤1→0≤t→t≤1→entropyDefect s t≤q*binEntropy (adaptiveZero DBase s t))
    (hKnot:∀s t:ℝ,0≤s→s≤1→0≤t→t≤1→Q*T s*T t≤q*binEntropy (adaptiveZero DKnot s t))
    (hArc:∀s t:ℝ,0≤s→s≤1→0≤t→t≤1→entropyDefect s t+amp s*amp t-delta≤q*binEntropy (adaptiveZero DArc s t))
    (hTail:let P:=uniformLaw V
      ∀(k:Fin (n+2))(σ:Equiv.Perm (Fin (n+1)))(j:Fin r),
      (tailProfile P read tail σ j).e/25000≤
      (tailProfile P read tail σ j).tailBase+
      traceIncome P (fullOrder read tail σ) (traceView read (maskAt (n+1) k σ)) (j.natAdd (n+1))-
      m*(tailProfile P read tail σ j).e):
    let P:=uniformLaw V
    corePhysicalAt n P read tail t bu bv+tailAvg P read tail≤
      (mu+1/2)*delta*(n+1:ℕ):=by
  dsimp only
  let P:=uniformLaw V
  let X:=coreProfile P read tail
  let G(σ:Equiv.Perm (Fin (n+1))):ℝ:=
    ∑i:Fin (n+1+r),nativeGlobal (push P (fullOrder read tail σ)) coreIndicator i
  let L(k:Fin (n+2))(σ:Equiv.Perm (Fin (n+1))):ℝ:=
    localMaskScore P read tail DBase DArc t bu bv (maskAt (n+1) k σ) σ
  let Early(k:Fin (n+2))(σ:Equiv.Perm (Fin (n+1))):ℝ:=freshSum (n+1) k σ (maskMoment P read early)
  let Late(k:Fin (n+2))(σ:Equiv.Perm (Fin (n+1))):ℝ:=
    ∑j:Fin (n+1),if k.val≤j.val then (X σ j).late+(X σ j).amp^2/2 else 0
  let U(k:Fin (n+2))(σ:Equiv.Perm (Fin (n+1))):ℝ:=freshSum (n+1) k σ (maskMoment P read (fun x=>x*(1-x)))
  let Ww(k:Fin (n+2))(σ:Equiv.Perm (Fin (n+1))):ℝ:=
    ∑j:Fin (n+1),if k.val≤j.val then (X σ j).kv else 0
  let B(σ:Equiv.Perm (Fin (n+1))):ℝ:=∑j:Fin (n+1),(X σ j).base
  let Tail(σ:Equiv.Perm (Fin (n+1))):ℝ:=∑j:Fin r,(tailProfile P read tail σ j).e/25000
  have hpoint(k:Fin (n+2))(σ:Equiv.Perm (Fin (n+1))):
      B σ+Tail σ+Early k σ+Late k σ+2*t*bu*U k σ+2*q*t*bv*Ww k σ≤G σ+L k σ:=
    actual_mask_lower P read tail k (Nat.le_of_lt_succ k.isLt) σ t bu bv t0.le hu hv (hTail k σ)
  have h1:=cavg_mono (n+1) t ⟨t0.le,t1⟩ _ _ hpoint
  simp_rw [cavg_add,cavg_mul,cavg_indep] at h1
  have hG(σ:Equiv.Perm (Fin (n+1))):G σ≤mu*delta*(n+1:ℕ):=by
    have H:=global_profile_budget (fullOrder read tail σ) (fullOrder_injective read tail hg σ) join
      (fullOrder_join read tail join hj htj σ) coreIndicator DBase DKnot DArc delta d0 baseline hKnot hArc
    rw [card_coreIndicator] at H
    exact H
  have hGavg:=oavg_mono (n+1) G (fun _=>mu*delta*(n+1:ℕ)) hG
  rw [oavg_const] at hGavg
  have hL:=actual_random_cut read tail hg join hj htj DBase DArc delta t bu bv t0 t1 hv hBase hArc
  change cavg (n+1) t L≤delta*(n+1:ℕ)/2+(n+1:ℕ)*t*(1-t)*(bu^2+q*bv^2) at hL
  have hE:cavg (n+1) t Early=(1-t)*(∑j:Fin (n+1),dens n j t*coreRank P read tail Profile.early j):=by
    unfold Early
    rw [cavg_early]
    simp_rw [next_mask_moment P read tail]
    rfl
  have hU:cavg (n+1) t U=(1-t)*(∑j:Fin (n+1),dens n j t*coreRank P read tail Profile.du j):=by
    unfold U
    rw [cavg_early]
    simp_rw [next_mask_moment P read tail]
    rfl
  have hLate:cavg (n+1) t Late=∑j:Fin (n+1),surv n j t*coreRank P read tail (fun X=>X.late+X.amp^2/2) j:=by
    unfold Late
    rw [cavg_late]
    rfl
  have hW:cavg (n+1) t Ww=∑j:Fin (n+1),surv n j t*coreRank P read tail Profile.kv j:=by
    unfold Ww
    rw [cavg_late]
    rfl
  rw [hE,hU,hLate,hW] at h1
  change _+tailAvg P read tail≤_
  unfold corePhysicalAt
  change oavg (n+1) B+_+_+_+_-_+oavg (n+1) Tail≤_
  nlinarith only [h1,hL,hGavg]

#print axioms next_mask_moment
#print axioms core_physical_upper
end FranklRecovery.Features
