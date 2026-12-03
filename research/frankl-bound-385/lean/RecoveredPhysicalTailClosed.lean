import RecoveredActualTailPositive
import RecoveredActualMaskLower
open Real FranklEntropy
open scoped BigOperators
noncomputable section
namespace FranklRecovery.Features
open RecoveredMask Rank Scalar NativeTail Verified
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2200000
variable {V:Type}[Fintype V]

theorem nativeProfile_push_eq {N:ℕ}(P:Law V)(g:V→Fin N→Bool)(i:Fin N):
    nativeProfile (push P g) i=actualProfile (push P (history g i)) (localProb P (bit g i) (history g i)):=by
  have J:joint (push P g) (bit id i) (history id i)=joint P (bit g i) (history g i):=by
    unfold joint
    rw [push_comp]
    rfl
  unfold nativeProfile histLaw native localProb
  rw [push_comp,J]
  rfl

/-- The tail hypothesis in the actual mask lower bound is discharged for
the very same finite law, physical order, native prefix, and mask trace. -/
theorem actual_mask_tail {n r:ℕ}(P:Law V)(read:V→Fin n→Bool)(tail:V→Fin r→Bool)
    (k:ℕ)(hk:k≤n)(σ:Equiv.Perm (Fin n))
    (hfreq:∀j:Fin r,s0-eps≤(push P (bit tail j)).mass false)
    (hpeel:∀j:Fin r,(tailProfile P read tail σ j).e≤z0)(j:Fin r):
    (tailProfile P read tail σ j).e/25000≤(tailProfile P read tail σ j).tailBase+
      traceIncome P (fullOrder read tail σ) (traceView read (maskAt n k σ)) (j.natAdd n)-
      m*(tailProfile P read tail σ j).e:=by
  let i:=j.natAdd n
  let g:=fullOrder read tail σ
  let tr:=traceView read (maskAt n k σ)
  have hki:k ≤ i.val:=by dsimp [i];omega
  have hb:bit g i=bit tail j:=by funext v; simp [g,i,bit]
  have hs:s0-eps≤(push P (bit g i)).mass false:=by rw [hb];exact hfreq j
  have hpr:tailProfile P read tail σ j=
      actualProfile (push P (history g i)) (localProb P (bit g i) (history g i)):=
    nativeProfile_push_eq P g i
  have hL:=hpeel j
  rw [hpr] at hL
  have H:=native_tail_positive P (bit g i) (history g i) tr (traceFromHistory k σ i hki)
    (trace_coarse read tail σ k i hki) hs hL
  rw [hpr]
  exact H

#print axioms nativeProfile_push_eq
#print axioms actual_mask_tail
end FranklRecovery.Features

