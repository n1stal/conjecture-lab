module
public import MomentSupportAffine
public import MomentSupportCase1
@[expose] public section
open Polynomial Finset BigOperators
namespace WangMomentSharp
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
variable {I:Type*}[Fintype I][DecidableEq I]

lemma derivative_top_identity {k:ℕ}{τ σ:I}{r m c h}(H:SupportConditions k τ σ r m c h)
    (hcard:Fintype.card I=k+2):
    let s:Finset I:=univ.erase σ
    let D:=nodeDen s (sqNodes r)
    (∑i∈s,slopeR c h (r i)/(r i*D i))=(2*r τ-1)/((r τ)^2*D τ):=by
  dsimp
  let s:Finset I:=univ.erase σ
  let y:=sqNodes r
  let D:=nodeDen s y
  have hs:s.card=k+1:=by simp [s,hcard]
  have hτ:τ∈s:=mem_erase.mpr ⟨support_top_ne_min H,mem_univ _⟩
  obtain ⟨P,hP,hPd⟩:=h_factor_X h k H.kpos H.hzero H.hdegree
  let K:ℝ[X]:=P-C 2*h.derivative
  have hKd:K.natDegree≤k-1:=by
    dsimp [K]
    apply (natDegree_sub_le _ _).trans
    apply max_le hPd
    have hd: (C (2:ℝ)*h.derivative).natDegree≤h.derivative.natDegree:=natDegree_C_mul_le _ _
    exact hd.trans ((natDegree_derivative_le h).trans (Nat.sub_le_sub_right H.hdegree 1))
  have hd:K.natDegree<s.card-1:=by rw [hs];have hk:=H.kpos;omega
  have H0:=lagrange_zero s y H.inj K hd
  have he(i:I)(hi:i∈s):
      2*c*K.eval (y i)/D i = slopeR c h (r i)/(r i*D i)-
        (if i=τ then (2*r τ-1)/((r τ)^2*D τ) else 0):=by
    have hy0:y i≠0:=(support_sq_pos H i).ne'
    have hr0:r i≠0:=H.nonzero i
    have hD: D i≠0:=nodeDen_ne_zero s y H.inj i
    have hPi:=h_factor_X_eval h P hP (y i) hy0
    by_cases htop:i=τ
    · subst i
      rw [show K.eval (y τ)=h.eval (y τ)/(y τ)-2*h.derivative.eval (y τ) by simp [K,hPi]]
      unfold slopeR
      dsimp only [y,sqNodes] at *
      simp
      field_simp [H.nonzero τ,hD]
      nlinarith only [H.htop]
    · have hσ:i≠σ:=(mem_erase.mp hi).1
      rw [show K.eval (y i)=h.eval (y i)/(y i)-2*h.derivative.eval (y i) by simp [K,hPi]]
      rw [show h.eval (y i)=r i from H.hinner i htop hσ]
      unfold slopeR
      dsimp only [y,sqNodes]
      simp [htop]
      field_simp [hr0,hD]
  have HE:(∑i∈s,2*c*K.eval (y i)/D i)=0:=by
    have HH:(∑i∈s,2*c*K.eval (y i)/D i)=2*c*(∑i∈s,K.eval (y i)/D i):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl;intro i hi;ring
    rw [HH,H0,mul_zero]
  rw [show (∑i∈s,2*c*K.eval (y i)/D i)=
      ∑i∈s,(slopeR c h (r i)/(r i*D i)-(if i=τ then (2*r τ-1)/((r τ)^2*D τ) else 0)) from sum_congr rfl he,
      Finset.sum_sub_distrib,Finset.sum_ite_eq',ite_eq_left hτ] at HE
  exact sub_eq_zero.mp HE

lemma coefficient_affine_ratio {k:ℕ}{τ σ:I}{r m c h}(H:SupportConditions k τ σ r m c h)
    (lam t:ℝ)(hlam:0<lam)(ht0:0<t)(ht1:t<1)
    (hL:∀i,(m i:ℝ)*(r i)^3*nodeDen univ (sqNodes r) i=lam*(sqNodes r i-t))
    (i:I)(hi:i≠τ)(hσ:i≠σ)(hy1:sqNodes r i<1):
    let D:=nodeDen (univ.erase σ) (sqNodes r)
    1-(m i:ℝ)*(r i)^3*D i/((r τ)^3*D τ)=
      (1-t)*(sqNodes r τ-sqNodes r i)/((sqNodes r τ-t)*(1-sqNodes r i)):=by
  dsimp
  let y:=sqNodes r
  let D:=nodeDen (univ.erase σ) y
  have hmin:y σ=1:=by simp [y,sqNodes,H.minval]
  have htτ:y τ>1:=by unfold y sqNodes;nlinarith [H.top]
  have hY0:y τ-t≠0:=by linarith
  have hY1:1-y i≠0:=by linarith
  have hDτ:D τ≠0:=nodeDen_ne_zero _ y H.inj τ
  have hrt:r τ≠0:=H.nonzero τ
  have htL:=hL τ
  have hiL:=hL i
  rw [H.mtop,Nat.cast_one,one_mul,nodeDen_erase_other univ y τ σ (mem_univ σ) (support_top_ne_min H),hmin] at htL
  rw [nodeDen_erase_other univ y i σ (mem_univ σ) hσ,hmin] at hiL
  have htop:(r τ)^3*D τ=lam*(y τ-t)/(y τ-1):=by
    apply (eq_div_iff (show y τ-1≠0 by linarith)).mpr
    nlinarith only [htL]
  have hint:(m i:ℝ)*(r i)^3*D i=lam*(y i-t)/(y i-1):=by
    apply (eq_div_iff (show y i-1≠0 by linarith)).mpr
    nlinarith only [hiL]
  change 1-(m i:ℝ)*(r i)^3*D i/((r τ)^3*D τ)=
      (1-t)*(y τ-y i)/((y τ-t)*(1-y i))
  rw [htop,hint]
  field_simp [hlam.ne',hY0,hY1,show y τ-1≠0 by linarith,show y i-1≠0 by linarith]
  ring

theorem case2_tangent_contradiction {k:ℕ}{τ σ:I}{r m c h}(H:SupportConditions k τ σ r m c h)
    (hcard:Fintype.card I=k+2)(lam t:ℝ)(hlam:0<lam)(ht0:0<t)(ht1:t<1)
    (hL:∀i,(m i:ℝ)*(r i)^3*nodeDen univ (sqNodes r) i=lam*(sqNodes r i-t))
    (hy1:∀i≠τ,i≠σ→sqNodes r i<1)
    (hResidue:let D:=nodeDen (univ.erase σ) (sqNodes r)
      ∑i∈interior τ σ,(sqNodes r τ-sqNodes r i)*slopeR c h (r i)/
        ((1-sqNodes r i)*(sqNodes r i)^2*(D i)^2)≤0):False:=by
  let s:Finset I:=univ.erase σ
  let q:Finset I:=interior τ σ
  let y:=sqNodes r
  let D:=nodeDen s y
  let R:=slopeR c h ∘ r
  have hs:s.card=k+1:=by simp [s,hcard]
  have hτ:τ∈s:=mem_erase.mpr ⟨support_top_ne_min H,mem_univ _⟩
  have hq:s.erase τ=q:=by ext i;simp [s,q,interior,and_left_comm,and_comm]
  have hD(i:I):D i≠0:=nodeDen_ne_zero s y H.inj i
  have hy0(i:I):y i≠0:=(support_sq_pos H i).ne'
  have hm0(i:I):(m i:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt (H.mpos i))
  have hT:=support_tangent_nodal H s hs (by simp [s])
  rw [ite_eq_left hτ,←Finset.sum_erase_add _ _ hτ,hq,H.mtop,Nat.cast_one,one_mul] at hT
  change 2/(y τ^2*D τ^2)≤(∑i∈q,R i/((m i:ℝ)*y i^2*D i^2))+R τ/(y τ^2*D τ^2) at hT
  have hDer:=derivative_top_identity H hcard
  dsimp only at hDer
  change ∑i∈s,R i/(r i*D i)=(2*r τ-1)/((r τ)^2*D τ) at hDer
  rw [←Finset.sum_erase_add _ _ hτ,hq] at hDer
  have hTop:R τ/(y τ^2*D τ^2)-2/(y τ^2*D τ^2)=
      -1/((r τ)^5*D τ^2)-(∑i∈q,R i/(r i*D i))/((r τ)^3*D τ):=by
    have hf:(R τ/(r τ*D τ))/((r τ)^3*D τ)=R τ/(y τ^2*D τ^2):=by
      dsimp [y,sqNodes]
      ring
    have hDer' := congrArg (fun z:ℝ=>z/((r τ)^3*D τ)) hDer
    rw [add_div,hf] at hDer'
    have hConst:((2*r τ-1)/((r τ)^2*D τ))/((r τ)^3*D τ)-2/(y τ^2*D τ^2)=
      -1/((r τ)^5*D τ^2):=by
      dsimp [y,sqNodes]
      field_simp [H.nonzero τ,hD τ] ; ring
    linarith
  have hCoeff (i:I)(hi:i∈q):
      R i/((m i:ℝ)*y i^2*D i^2) - (R i/(r i*D i))/((r τ)^3*D τ)=
      ((1-t)/(y τ-t))*((y τ-y i)*R i/((m i:ℝ)*(1-y i)*y i^2*D i^2)):=by
    have hh: i≠τ∧i≠σ:=(mem_interior_iff τ σ i).mp hi
    have hC:=coefficient_affine_ratio H lam t hlam ht0 ht1 hL i hh.1 hh.2 (hy1 i hh.1 hh.2)
    dsimp only at hC
    change 1-(m i:ℝ)*(r i)^3*D i/((r τ)^3*D τ)=
      (1-t)*(y τ-y i)/((y τ-t)*(1-y i)) at hC
    have hEq:R i/((m i:ℝ)*y i^2*D i^2) - (R i/(r i*D i))/((r τ)^3*D τ)=
       R i/((m i:ℝ)*y i^2*D i^2)*(1-(m i:ℝ)*(r i)^3*D i/((r τ)^3*D τ)):=by
      dsimp [y,sqNodes]
      field_simp [hm0 i,H.nonzero i,H.nonzero τ,hD i,hD τ]
    rw [hEq,hC]
    have htne:y τ-t≠0:=by dsimp [y,sqNodes];nlinarith [H.top]
    have hine:1-y i≠0:=by exact sub_ne_zero.mpr (ne_of_gt (hy1 i hh.1 hh.2))
    field_simp [hm0 i,hy0 i,hD i,htne,hine]
  let A:ℝ:=(1-t)/(y τ-t)
  have hA:0<A:=by
    apply div_pos (by linarith)
    dsimp [y,sqNodes]
    nlinarith [H.top]
  have hSum:(∑i∈q,R i/((m i:ℝ)*y i^2*D i^2))+
        (R τ/(y τ^2*D τ^2)-2/(y τ^2*D τ^2))=
    A*(∑i∈q,(y τ-y i)*R i/((m i:ℝ)*(1-y i)*y i^2*D i^2))-1/((r τ)^5*D τ^2):=by
    have hSD:(∑i∈q,R i/(r i*D i))/((r τ)^3*D τ)=∑i∈q,(R i/(r i*D i))/((r τ)^3*D τ):=by simp [div_eq_mul_inv,Finset.sum_mul]
    rw [hTop,hSD,show A*(∑i∈q,(y τ-y i)*R i/((m i:ℝ)*(1-y i)*y i^2*D i^2))=
      ∑i∈q,A*((y τ-y i)*R i/((m i:ℝ)*(1-y i)*y i^2*D i^2)) from Finset.mul_sum _ _ _]
    calc
      _=(∑i∈q,(R i/((m i:ℝ)*y i^2*D i^2) - (R i/(r i*D i))/((r τ)^3*D τ)))-1/((r τ)^5*D τ^2):=by rw [Finset.sum_sub_distrib];ring
      _= _:=by congr 1;apply Finset.sum_congr rfl;intro i hi;exact hCoeff i hi
  have hMult:(∑i∈q,(y τ-y i)*R i/((m i:ℝ)*(1-y i)*y i^2*D i^2))≤
    ∑i∈q,(y τ-y i)*R i/((1-y i)*y i^2*D i^2):=by
    apply Finset.sum_le_sum
    intro i hi
    have hh: i≠τ∧i≠σ:=(mem_interior_iff τ σ i).mp hi
    have hSlope:=slope_div_mult_le H i hh.1 hh.2
    have hcoef:0≤(y τ-y i)/((1-y i)*y i^2*D i^2):=by
      apply div_nonneg (sub_nonneg.mpr (support_sq_lt_top H i hh.1).le)
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hy1 i hh.1 hh.2).le) (sq_nonneg _)) (sq_nonneg _)
    have hle:=mul_le_mul_of_nonneg_left hSlope hcoef
    change (R i/(m i:ℝ))≤R i at hSlope
    have hine:1-y i≠0:=sub_ne_zero.mpr (ne_of_gt (hy1 i hh.1 hh.2))
    calc
      _=((y τ-y i)/((1-y i)*y i^2*D i^2))*(R i/(m i:ℝ)):=by field_simp [hm0 i,hy0 i,hD i,hine]
      _≤((y τ-y i)/((1-y i)*y i^2*D i^2))*R i:=by exact mul_le_mul_of_nonneg_left hSlope hcoef
      _=_:=by ring
  have hRes:(∑i∈q,(y τ-y i)*R i/((1-y i)*y i^2*D i^2))≤0:=hResidue
  have hN:0≤A*(∑i∈q,(y τ-y i)*R i/((m i:ℝ)*(1-y i)*y i^2*D i^2))-1/((r τ)^5*D τ^2):=by linarith [hT,hSum]
  have hneg:0<1/((r τ)^5*D τ^2):=by
    apply div_pos (by norm_num)
    exact mul_pos (pow_pos (by linarith [H.top]) _) (sq_pos_of_ne_zero (hD τ))
  have hP:=mul_nonpos_of_nonneg_of_nonpos hA.le (hMult.trans hRes)
  linarith

#print axioms case2_tangent_contradiction
end
end WangMomentSharp
