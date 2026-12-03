import RecoveredNativeBudget
import RecoveredCoupledMask
open scoped BigOperators
open Real
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {V:Type}[Fintype V][Nonempty V]

theorem independent_push_join {r:ℕ}(P:Law V)(g:V→Fin r→Bool)(join:V→V→V)
    (hj:∀u v i,g (join u v) i=(g u i||g v i)):
    push (push (independent P P) (fun z=>join z.1 z.2)) g=
      push (independent (push P g) (push P g)) (unionBits id):=by
  rw [push_comp,←push_independent]
  rw [push_comp]
  congr 1
  funext z i
  exact hj z.1 z.2 i

def fibreScore {r:ℕ}(P:Law (Fin r→Bool))(f:Fin r→ℝ→ℝ)(m:ℝ):ℝ:=
  ∑i,((nativeMu P i-m)*nativeH P i+(nativeFeatureMean P i (f i))^2/2)

/-- A genuine fibre law; independent and coherent joins are actual rows.
The lower bounds and error depend on the very same adaptive response. -/
theorem physical_local_score {r:ℕ}(P:Law V)(g:V→Fin r→Bool)(hg:Function.Injective g)
    (join:V→V→V)(hj:∀u v i,g (join u v) i=(g u i||g v i))
    (D:Fin r→Perturbation)(f:Fin r→ℝ→ℝ)(err:Fin r→ℝ)(m q:ℝ)
    (hq:0≤q)(hqm:q=2*m-1)
    (hk:∀i (s t:ℝ),0≤s→s≤1→0≤t→t≤1→
      entropyDefect s t+f i s*f i t-err i≤q*binEntropy (adaptiveZero (D i) s t)):
    fibreScore (push P g) f m+
      (H P-H (push (independent P P) (fun z=>join z.1 z.2))+
        q*(H P-H (RecoveredMask.adaptiveOut P g join D)))/2 ≤ (∑i,err i)/2:=by
  let R:=push P g
  let U:=push (independent P P) (fun z=>join z.1 z.2)
  let W:=RecoveredMask.adaptiveOut P g join D
  have h1:=independent_union_entropy R id
  rw [←independent_push_join P g join hj,H_push_inj _ hg] at h1
  change (∑ i:Fin r,independentBase R id i)≤H U at h1
  have h2:=recovered_adaptive_CID_entropy r R D (fun _=>1) err f q hq
    (fun _=>zero_le_one) (fun i s t s0 s1 t0 t1=>by simpa using hk i s t s0 s1 t0 t1)
  rw [←RecoveredMask.adaptiveOut_entropy P g hg join hj D] at h2
  simp only [nativeCIDLower,one_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib] at h2
  change (∑i:Fin r,nativeDefect R i)+(∑i:Fin r,(nativeFeatureMean R i (f i))^2)-
    (∑i:Fin r,err i)≤q*H W at h2
  have hI: (∑ i:Fin r,nativeDefect R i)+(∑ i:Fin r,independentBase R id i)=
      2*(∑ i:Fin r,nativeMu R i*nativeH R i):=by
    rw [←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [native_independent_identity]
    ring
  have hE:=sum_nativeH R
  rw [show H R=H P from H_push_inj _ hg] at hE
  have hS:fibreScore R f m=(∑ i:Fin r,nativeMu R i*nativeH R i)-m*H P+
      (∑i:Fin r,(nativeFeatureMean R i (f i))^2)/2:=by
    unfold fibreScore
    simp_rw [sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,div_eq_mul_inv,←Finset.sum_mul,hE]
  change fibreScore R f m+(H P-H U+q*(H P-H W))/2≤_
  rw [hS,hqm] at *
  nlinarith only [h1,h2,hI]

#print axioms physical_local_score
end FranklEntropy
