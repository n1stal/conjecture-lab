module
public import VolumeNorms
@[expose] public section
open Finset
open scoped BigOperators
namespace AbsoluteVolume
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 1200000

/-- A near-optimal square-root trace allocation has every diagonal mass
within a dimension-independent square-root error of the mean. -/
theorem trace_alloc_bound {I:Type*}[Fintype I](t:I→ℝ)(h0:∀i,0≤t i)(ht:∑i,t i=1)
    (d:ℝ)(hd:0≤d)(hm:2≤Fintype.card I)
    (hs:(Fintype.card I:ℝ)-d≤(∑i,Real.sqrt (t i))^2)(i:I):
    t i≤1/(Fintype.card I:ℝ)+2*Real.sqrt d:=by
  let m:ℝ:=Fintype.card I
  have m2:2≤m:=by change (2:ℝ)≤(Fintype.card I:ℝ);exact_mod_cast hm
  have mp:0<m:=by linarith
  let u:I→ℝ:=fun j=>Real.sqrt (t j)
  have u0(j:I):0≤u j:=Real.sqrt_nonneg _
  have usq(j:I):(u j)^2=t j:=Real.sq_sqrt (h0 j)
  have sumsq:∑j,u j^2=1:=by simp_rw [usq];exact ht
  let S:=∑j,u j
  have S0:0≤S:=sum_nonneg fun _ _=>u0 _
  have cs:S^2≤m:=by
    have e:=sum_mul_sq_le_sq_mul_sq (s:=univ) u (fun _=> (1:ℝ))
    simpa [S,m,sumsq] using e
  let avg:=S/m
  have var:∑j,(u j-avg)^2=1-S^2/m:=by
    simp_rw [sub_sq]
    rw [sum_add_distrib,sum_sub_distrib,sumsq]
    simp only [sum_const,card_univ,nsmul_eq_mul]
    have e:(∑j: I,2*u j*avg)=2*S*avg:=by simp [S,Finset.sum_mul,Finset.mul_sum]
    rw [e]
    dsimp [avg]
    change 1-2*S*(S/m)+m*(S/m)^2=_
    field_simp
    ring
  have hvar:∑j,(u j-avg)^2≤d/m:=by
    rw [var]
    apply (le_div_iff₀ mp).mpr
    field_simp
    change m-d≤S^2 at hs
    linarith
  have hi:(u i-avg)^2≤d/m:=
    (single_le_sum (fun j _=>sq_nonneg (u j-avg)) (mem_univ i)).trans hvar
  have hsmall:(u i-avg)^2≤d:=hi.trans (div_le_self hd (by linarith))
  have err:u i-avg≤Real.sqrt d:=by
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt hsmall)
  have rm:0<Real.sqrt m:=Real.sqrt_pos_of_pos mp
  have rm2:(Real.sqrt m)^2=m:=Real.sq_sqrt mp.le
  have Sbound:S≤Real.sqrt m:=(Real.le_sqrt S0 mp.le).2 cs
  have avgbound:avg≤1/Real.sqrt m:=by
    dsimp [avg]
    apply (div_le_div_iff₀ mp rm).2
    nlinarith [mul_le_mul_of_nonneg_right Sbound rm.le]
  let c:=1/Real.sqrt m
  have c0:0≤c:=by positivity
  have csq:c^2=1/m:=by dsimp [c];rw [div_pow,rm2,one_pow]
  have c1:c≤1:=by
    dsimp [c];apply (div_le_iff₀ rm).2; nlinarith
  have ui1:u i≤1:=by
    have hi':t i≤1:=by rw [←ht];exact single_le_sum (fun j _=>h0 j) (mem_univ i)
    nlinarith [u0 i,usq i]
  have diff:u i-c≤Real.sqrt d:=by dsimp [c] at *;linarith
  by_cases hc:u i≤c
  · have sqle:(u i)^2≤c^2:=by nlinarith [u0 i]
    rw [usq i,csq] at sqle
    exact sqle.trans (by change 1/m≤1/m+2*Real.sqrt d; linarith [Real.sqrt_nonneg d])
  · have sumle:u i+c≤2:=by linarith
    have hh: (u i-c)*(u i+c)≤Real.sqrt d*2:=
      mul_le_mul diff sumle (by linarith [u0 i,c0]) (Real.sqrt_nonneg _)
    change t i≤1/m+2*Real.sqrt d
    nlinarith [usq i,csq]

#print axioms trace_alloc_bound
end
end AbsoluteVolume
