import RecoveredLocalScore
open scoped BigOperators
open Real
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000
namespace FranklEntropy
attribute [local instance] Classical.propDecidable

def nativeIndependentScore {r:ℕ}(P:Law (Fin r→Bool))(i:Fin r):ℝ:=
  (2*nativeMu P i-1)*nativeH P i-nativeDefect P i

theorem native_independent_score_upper {r:ℕ}(P:Law (Fin r→Bool))
    (hU:H (push (independent P P) (unionBits id))≤H P):
    (∑i,nativeIndependentScore P i)≤0:=by
  have h:= (independent_union_entropy P id).trans hU
  have E(i:Fin r):nativeIndependentScore P i=independentBase P id i-nativeH P i:=by
    unfold nativeIndependentScore
    linarith only [native_independent_identity P i]
  simp_rw [E,Finset.sum_sub_distrib,sum_nativeH]
  linarith only [h]

/-- A global adaptive coupling with arbitrary native choice of kernels.
The function g is the per-profile gain; actual c in [0,1] accounts
for the defect required in the selected scalar kernel. -/
theorem native_global_gain_upper {r:ℕ}(P:Law (Fin r→Bool))(D:Fin r→Perturbation)
    (c err gain:Fin r→ℝ)(f:Fin r→ℝ→ℝ)(m q:ℝ)
    (hq:0≤q)(hqm:q=2*m-1)(hc:∀i,0≤c i)
    (hk:∀i (s t:ℝ),0≤s→s≤1→0≤t→t≤1→
      c i*entropyDefect s t+f i s*f i t-err i≤q*binEntropy (adaptiveZero (D i) s t))
    (hg:∀i,nativeDefect P i+gain i≤c i*nativeDefect P i+(nativeFeatureMean P i (f i))^2)
    (hU:H (push (independent P P) (unionBits id))≤H P)
    (hV:H (push (adaptivePair r D P) (unionBits id))≤H P):
    (∑i,(gain i-2*(m-nativeMu P i)*nativeH P i))≤∑i,err i:=by
  have h1:=native_independent_score_upper P hU
  have h2: (∑i,nativeCIDLower P c err f i)≤q*H P:=
    (recovered_adaptive_CID_entropy r P D c err f q hq hc hk).trans
      (mul_le_mul_of_nonneg_left hV hq)
  have h3:(∑i,((nativeDefect P i+gain i)-err i))≤q*H P:=
    (Finset.sum_le_sum (fun i _=>sub_le_sub_right (hg i) (err i))).trans h2
  have hE:=sum_nativeH P
  unfold nativeIndependentScore at h1
  simp_rw [sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum] at h1
  simp_rw [Finset.sum_sub_distrib,Finset.sum_add_distrib] at h3
  simp_rw [Finset.sum_sub_distrib, mul_sub,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [hqm] at *
  rw [hE] at h1 ⊢
  nlinarith only [h1,h3,hE]

#print axioms native_independent_score_upper
#print axioms native_global_gain_upper
end FranklEntropy
