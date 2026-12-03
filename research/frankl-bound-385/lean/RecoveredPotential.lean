import RecoveredPosteriorConvex
open scoped BigOperators
open Real
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {Ω U V:Type}[Fintype Ω][Fintype U][Fintype V]

/-- Peng's adjacent-anchor early potential plus the global minimum
of late affine-in-entropy tangent offers. This lemma requires only
a mean and two scalar inequalities, not any conditional entropy estimate. -/
theorem adjacent_anchor_offer (R:Law U)(x:U→ℝ)(m L U0 EL EU KL KU:ℝ)
    (a:ℝ)(ha:a=∑j,R.mass j*x j)(t:ℝ)(t0:0≤t)(t1:t≤1)
    (ht:a=(1-t)*L+t*U0)(late:ℝ→ℝ)
    (hL:∀j,late (x j)≤(L-m)*binEntropy (x j)-EL-KL*(x j-L))
    (hU:∀j,late (x j)≤(U0-m)*binEntropy (x j)-EU-KU*(x j-U0)):
    (1-t)*EL+t*EU+t*(1-t)*(U0-L)*(KL-KU)+∑j,R.mass j*late (x j)≤
      (a-m)*∑j,R.mass j*binEntropy (x j):=by
  let e:=∑j,R.mass j*binEntropy (x j)
  let z:=∑j,R.mass j*late (x j)
  have lower(s E K:ℝ)(h:∀j,late (x j)≤(s-m)*binEntropy (x j)-E-K*(x j-s)):
      z≤(s-m)*e-E-K*(a-s):=by
    calc
      z≤∑j,R.mass j*((s-m)*binEntropy (x j)-E-K*(x j-s)):=
        Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (h j) (R.nonneg j))
      _=(s-m)*e-E-K*(a-s):=by
        unfold e
        have hsum: (∑j,R.mass j*x j)=a:=ha.symm
        simp_rw [mul_sub,Finset.sum_sub_distrib,mul_left_comm (R.mass _),←Finset.mul_sum,
          ←Finset.sum_mul,R.total,one_mul,hsum]
  have left:=mul_le_mul_of_nonneg_left (lower L EL KL hL) (show 0≤1-t by linarith only [t1])
  have right:=mul_le_mul_of_nonneg_left (lower U0 EU KU hU) t0
  change (1-t)*EL+t*EU+t*(1-t)*(U0-L)*(KL-KU)+z≤(a-m)*e
  rw [ht] at *
  nlinarith only [left,right]

/-- The early and late potential property is evaluated on the ACTUAL
conditional law of the later native probability in each earlier fibre.
Square Jensen is applied only after genuine disintegration. -/
theorem prefix_fibre_lower (P:Law Ω)(x:Ω→Bool)(u:Ω→U)(d:Ω→V)(e:U→V)(he:d=e∘u)
    (m:ℝ)(early late B:ℝ→ℝ)
    (hp:∀(R:Law U)(X:U→ℝ), (∀a,0≤X a)→(∀a,X a≤1)→
      early (∑a,R.mass a*X a)+(∑a,R.mass a*late (X a))≤
       ((∑a,R.mass a*X a)-m)*(∑a,R.mass a*binEntropy (X a))):
    posteriorMoment P x d early+posteriorMoment P x u late+(posteriorMoment P x u B)^2/2≤
      ∑v,(push P d).mass v*
        (((push (givenLaw P d v) x).mass false-m)*posteriorMoment (givenLaw P d v) x u binEntropy+
         (posteriorMoment (givenLaw P d v) x u B)^2/2):=by
  let W:=push P d
  let C (v:V):=givenLaw P d v
  have hpoint(v:V): W.mass v*(early (localProb P x d v)+posteriorMoment (C v) x u late)≤
      W.mass v*(((push (C v) x).mass false-m)*posteriorMoment (C v) x u binEntropy):=by
    by_cases hv:W.mass v=0
    · rw [hv,zero_mul,zero_mul]
    · rw [←traceMean_eq_local P x d v hv]
      apply mul_le_mul_of_nonneg_left _ (W.nonneg v)
      have h:=hp (push (C v) u) (localProb (C v) x u)
        (fun a=>cond_nonneg _ _ _) (fun a=>cond_le_one _ _ _)
      have mE:=posteriorMoment_mean (C v) x u
      change (∑a,(push (C v) u).mass a*localProb (C v) x u a)=(push (C v) x).mass false at mE
      rwa [mE] at h
  have h1:=Finset.sum_le_sum (s:=Finset.univ) (fun v _=>hpoint v)
  simp_rw [mul_add,Finset.sum_add_distrib] at h1
  have eE:∑v,W.mass v*early (localProb P x d v)=posteriorMoment P x d early:=rfl
  have lE:∑v,W.mass v*posteriorMoment (C v) x u late=posteriorMoment P x u late:=
    posteriorMoment_disintegrate_coarse P x u d e he late
  rw [eE,lE] at h1
  have h2:=posteriorMoment_square_fibre P x u d e he B
  simp_rw [mul_add,Finset.sum_add_distrib,div_eq_mul_inv,←mul_assoc,←Finset.sum_mul]
  simp_rw [←mul_assoc] at h1
  change posteriorMoment P x d early+posteriorMoment P x u late ≤
    ∑i,(push P d).mass i*((push (givenLaw P d i) x).mass false-m)*posteriorMoment (givenLaw P d i) x u binEntropy at h1
  exact add_le_add h1 (mul_le_mul_of_nonneg_right h2 (by norm_num))

#print axioms adjacent_anchor_offer
#print axioms prefix_fibre_lower
end FranklEntropy
