import RecoveredFibreLower
import RecoveredNativeProtocol
open Real
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2900000
namespace FranklRecovery.Features
open FranklEntropy RecoveredMask Rank Scalar
variable {V:Type}[Fintype V]

def coreProfile {n r:ℕ}(P:Law V)(read:V→Fin n→Bool)(tail:V→Fin r→Bool)
    (σ:Equiv.Perm (Fin n))(j:Fin n):Profile:=
  nativeProfile (push P (fullOrder read tail σ)) (j.castAdd r)
def tailProfile {n r:ℕ}(P:Law V)(read:V→Fin n→Bool)(tail:V→Fin r→Bool)
    (σ:Equiv.Perm (Fin n))(j:Fin r):Profile:=
  nativeProfile (push P (fullOrder read tail σ)) (j.natAdd n)

def maskMoment {n:ℕ}(P:Law V)(read:V→Fin n→Bool)(f:ℝ→ℝ)(d:Fin n→Bool)(i:Fin n):ℝ:=
  posteriorMoment P (bit read i) (traceView read d) f

theorem exposedVariance_eq_moment {C:Type}[Fintype C](P:Law V)(d:V→C)(b:V→Bool):
    exposedVariance P d b=posteriorMoment P b d (fun x=>x*(1-x)):=by
  unfold exposedVariance posteriorMoment postZero
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc:(push P d).mass c=0
  · rw [hc,zero_mul,zero_mul]
  · rw [traceMean_eq_local P b d c hc]

theorem maskVariance_fresh {n:ℕ}(P:Law V)(read:V→Fin n→Bool)(k:ℕ)(σ:Equiv.Perm (Fin n)):
    (∑i:Fin n,exposedVariance P (traceView read (maskAt n k σ)) (bit read i))=
      freshSum n k σ (maskMoment P read (fun x=>x*(1-x))):=by
  unfold freshSum
  apply Finset.sum_congr rfl
  intro i _
  cases h:maskAt n k σ i
  · rw [mask_fibre_variance P read _ i h]
    simp [h]
  · rw [exposedVariance_eq_moment]
    simp [h,maskMoment]

theorem amp_endpoints:amp 0=0 ∧ amp 1=0:=by
  constructor
  · rw [←reg_amp (x:=0) (by norm_num) (by norm_num)]
    norm_num [regime,regAmp,W,DX,entropyDefect,u,FranklMaxCert.Psi.g]
  · rw [←reg_amp (x:=1) (by norm_num) (by norm_num)]
    norm_num [regime,regAmp,W,DX,entropyDefect,u,FranklMaxCert.Psi.g]

theorem arc_endpoints:Native.DArc.f 0=0 ∧ Native.DArc.f 1=0:=by
  have H:=Native.DArc.nonneg 0 (by norm_num) (by norm_num)
  have L:=Native.DArc.le_self 0 (by norm_num) (by norm_num)
  have G:=Native.DArc.nonneg 1 (by norm_num) (by norm_num)
  have R:=Native.DArc.le_compl 1 (by norm_num) (by norm_num)
  exact ⟨le_antisymm L H,le_antisymm (by simpa using R) G⟩

theorem core_displacement_at {n r:ℕ}(P:Law V)(read:V→Fin n→Bool)(tail:V→Fin r→Bool)
    (k:ℕ)(σ:Equiv.Perm (Fin n))(j:Fin n):
    let d:=traceView read (maskAt n k σ)
    let g:=fullOrder read tail σ
    (∑v,(push P d).mass v*((push (givenLaw P d v) (bit read (σ j))).mass false-
      diagMass (push (givenLaw P d v) g) Native.DArc (j.castAdd r)))=
      if k≤j.val then (coreProfile P read tail σ j).kv else 0:=by
  dsimp only
  let d:=traceView read (maskAt n k σ)
  let g:=fullOrder read tail σ
  let i:=j.castAdd r
  have hb:bit read (σ j)=bit g i:=by funext v;simp [bit,g,i]
  rw [hb]
  by_cases h:k ≤ j.val
  · rw [ite_eq_left h]
    have e: d=traceFromHistory k σ i h∘history g i:=trace_coarse read tail σ k i h
    rw [displacement_disintegrate P g d i Native.DArc _ e]
    rw [←nativeFeatureMean_as_moment]
    unfold coreProfile nativeProfile actualProfile expect nativeFeatureMean
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    unfold kArc Native.DArc
    ring
  · rw [ite_eq_right h]
    exact held_displacement_zero P g d i Native.DArc (fun c=>c (σ j))
      (trace_held_bit read tail σ k j (lt_of_not_ge h))
      arc_endpoints.1 arc_endpoints.2

theorem core_fibre_at {n r:ℕ}(P:Law V)(read:V→Fin n→Bool)(tail:V→Fin r→Bool)
    (k:ℕ)(σ:Equiv.Perm (Fin n))(j:Fin n):
    let d:=traceView read (maskAt n k σ)
    let g:=fullOrder read tail σ
    let X:=coreProfile P read tail σ j
    (if k≤j.val then maskMoment P read early (maskAt n k σ) (σ j)+X.late+X.amp^2/2 else 0)≤
      fibreCoord P g d (j.castAdd r) (physicalF (j.castAdd r)):=by
  dsimp only
  let d:=traceView read (maskAt n k σ)
  let g:=fullOrder read tail σ
  let i:=j.castAdd r
  let X:=coreProfile P read tail σ j
  have hb:bit read (σ j)=bit g i:=by funext v;simp [bit,g,i]
  rw [show physicalF i=amp by simp [physicalF,i]]
  by_cases h:k ≤ j.val
  · rw [ite_eq_left h]
    have e:d=traceFromHistory k σ i h∘history g i:=trace_coarse read tail σ k i h
    have H:=unheld_core_coord P g d i _ e
    rw [←nativeFeatureMean_as_moment,←nativeFeatureMean_as_moment] at H
    change posteriorMoment P (bit g i) d early+X.late+X.amp^2/2≤fibreCoord P g d i amp at H
    unfold maskMoment
    rw [hb]
    exact H
  · rw [ite_eq_right h]
    rw [held_coord_zero P g d i amp (fun c=>c (σ j))
      (trace_held_bit read tail σ k j (lt_of_not_ge h)) amp_endpoints.1 amp_endpoints.2]

theorem tail_fibre_at {n r:ℕ}(P:Law V)(read:V→Fin n→Bool)(tail:V→Fin r→Bool)
    (k:ℕ)(hk:k≤n)(σ:Equiv.Perm (Fin n))(j:Fin r):
    let d:=traceView read (maskAt n k σ)
    let g:=fullOrder read tail σ
    fibreCoord P g d (j.natAdd n) (physicalF (j.natAdd n))=
      traceIncome P g d (j.natAdd n)-m*(tailProfile P read tail σ j).e:=by
  dsimp only
  let i:=j.natAdd n
  let g:=fullOrder read tail σ
  let d:=traceView read (maskAt n k σ)
  have h:k ≤ i.val:=by
    dsimp [i]
    omega
  have H:=unheld_tail_coord P g d i _ (trace_coarse read tail σ k i h)
  rw [←nativeFeatureMean_as_moment] at H
  rw [show physicalF (j.natAdd n)=(fun _=>0) by simp [physicalF]]
  exact H

/-- A single real mask/order term, including the global budget, lower bounded
by native early and late scores and the SAME physical diagonal response.
The tail proof is supplied per tail slot as a genuine trace-dependent lemma. -/
theorem actual_mask_lower {n r:ℕ}(P:Law V)(read:V→Fin n→Bool)(tail:V→Fin r→Bool)
    (k:ℕ)(hk:k≤n)(σ:Equiv.Perm (Fin n))(t bU bV:ℝ)(_t0:0≤t)(_hu:0≤bU)(_hv:0≤bV)
    (hTail:∀j:Fin r,(tailProfile P read tail σ j).e/25000≤
      (tailProfile P read tail σ j).tailBase+
      traceIncome P (fullOrder read tail σ) (traceView read (maskAt n k σ)) (j.natAdd n)-
      m*(tailProfile P read tail σ j).e):
    let X:=coreProfile P read tail σ
    let d:=maskAt n k σ
    let g:=fullOrder read tail σ
    (∑j:Fin n,(X j).base)+(∑j:Fin r,(tailProfile P read tail σ j).e/25000)+
      freshSum n k σ (maskMoment P read early)+
      (∑j:Fin n,if k≤j.val then (X j).late+(X j).amp^2/2 else 0)+
      2*t*bU*freshSum n k σ (maskMoment P read (fun x=>x*(1-x)))+
      2*q*t*bV*(∑j:Fin n,if k≤j.val then (X j).kv else 0)
    ≤(∑i:Fin (n+r),nativeGlobal (push P g) coreIndicator i)+
      localMaskScore P read tail Native.DBase Native.DArc t bU bV d σ:=by
  dsimp only
  let X:=coreProfile P read tail σ
  let d:=maskAt n k σ
  let g:=fullOrder read tail σ
  let tr:=traceView read d
  have hA:(∑c,(push P tr).mass c*fibreScore (push (givenLaw P tr c) g) physicalF m)=
      ∑i:Fin (n+r),fibreCoord P g tr i (physicalF i):=fibreScore_coords P g tr _
  have hV:(∑i:Fin n,∑c,(push P tr).mass c*((push (givenLaw P tr c) (bit read i)).mass false-
       diagMass (push (givenLaw P tr c) g) Native.DArc ((σ.symm i).castAdd r)))=
      ∑j:Fin n,if k≤j.val then (X j).kv else 0:=by
    rw [←Equiv.sum_comp σ]
    apply Finset.sum_congr rfl
    intro j _
    rw [σ.symm_apply_apply]
    exact core_displacement_at P read tail k σ j
  have hE:(∑j:Fin n,if k≤j.val then maskMoment P read early d (σ j) else 0)=
      freshSum n k σ (maskMoment P read early):=by
    unfold freshSum
    conv_rhs=>rw [←Equiv.sum_comp σ]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h:k ≤ j.val
    · simp [d,maskAt,Nat.not_lt.mpr h,h]
    · simp [d,maskAt,lt_of_not_ge h,h]
  have hb:(∑i:Fin (n+r),(nativeGlobal (push P g) coreIndicator i+
      fibreCoord P g tr i (physicalF i)))=
      (∑j:Fin n,((X j).base+fibreCoord P g tr (j.castAdd r) (physicalF (j.castAdd r))))+
      (∑j:Fin r,((tailProfile P read tail σ j).tailBase+fibreCoord P g tr (j.natAdd n) (physicalF (j.natAdd n)))):=by
    rw [Fin.sum_univ_add]
    simp only [nativeGlobal,coreIndicator_core,coreIndicator_tail, ite_true,Bool.false_eq_true,ite_false]
    rfl
  have hc:(∑j:Fin n,((X j).base+ (if k≤j.val then maskMoment P read early d (σ j)+(X j).late+(X j).amp^2/2 else 0)))≤
      ∑j:Fin n,((X j).base+fibreCoord P g tr (j.castAdd r) (physicalF (j.castAdd r))):=
    Finset.sum_le_sum (fun j _=>add_le_add le_rfl (core_fibre_at P read tail k σ j))
  have ht:(∑j:Fin r,(tailProfile P read tail σ j).e/25000)≤
      ∑j:Fin r,((tailProfile P read tail σ j).tailBase+fibreCoord P g tr (j.natAdd n) (physicalF (j.natAdd n))):=by
    apply Finset.sum_le_sum
    intro j _
    rw [tail_fibre_at P read tail k hk σ j]
    linarith only [hTail j]
  have heq:(∑j:Fin n,((X j).base+ (if k≤j.val then maskMoment P read early d (σ j)+(X j).late+(X j).amp^2/2 else 0)))=
      (∑j:Fin n,(X j).base)+freshSum n k σ (maskMoment P read early)+
        ∑j:Fin n,if k≤j.val then (X j).late+(X j).amp^2/2 else 0:=by
    have eq(j:Fin n):(if k≤j.val then maskMoment P read early d (σ j)+(X j).late+(X j).amp^2/2 else 0)=
      (if k≤j.val then maskMoment P read early d (σ j) else 0)+(if k≤j.val then (X j).late+(X j).amp^2/2 else 0):=by
      split <;> simp_all <;> ring
    simp_rw [eq,Finset.sum_add_distrib]
    rw [hE]
    ring
  rw [heq] at hc
  have H:=add_le_add hc ht
  rw [←hb,Finset.sum_add_distrib] at H
  unfold localMaskScore
  change _ ≤ (∑ i:Fin (n+r),nativeGlobal (push P g) coreIndicator i)+
      ((∑c,(push P tr).mass c*fibreScore (push (givenLaw P tr c) g) physicalF m)+
        2*t*bU*(∑i:Fin n,exposedVariance P tr (bit read i))+
        2*q*t*bV*(∑i:Fin n,∑c,(push P tr).mass c*((push (givenLaw P tr c) (bit read i)).mass false-
        diagMass (push (givenLaw P tr c) g) Native.DArc ((σ.symm i).castAdd r))))
  rw [hA,hV,maskVariance_fresh]
  linarith only [H]

#print axioms actual_mask_lower
end FranklRecovery.Features
