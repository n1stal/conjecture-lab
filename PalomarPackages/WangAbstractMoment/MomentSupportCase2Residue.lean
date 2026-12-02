module
public import MomentSupport
public import Mathlib.Tactic.LinearCombination
@[expose] public section
open Polynomial Finset BigOperators
namespace WangMomentSharp
noncomputable section
set_option linter.unusedSectionVars false
variable {I:Type*}[Fintype I][DecidableEq I]

/-- Source (3.15), scalar comparison of the top and minimal exceptional
residues after applying the affine moment-weight identities. -/
lemma residue_case2_scalar (a c m t lam h0 h1:ℝ)
    (ha:1<a)(hc:0<c)(hm:0<m)(ht:0<t)(ht1:t<1)(hl:0<lam)
    (hh0:2*c*(a-h0)=2*a-1)(hh1:2*c*(-1-h1)=a/m):
    0≤2*c*(a^2-1)*m^2*(h1^2-1)/(lam^2*(1-t)^2)-
      2*c*a^2*(a^2-1)*(h0^2-a^2)/(lam^2*(a^2-t)^2):=by
  let x:=a/(2*c)
  let B:=(2*a-1)/(2*c)
  have hA:0<a:=by linarith
  have hx:0<x:=by positivity
  have hB:0<B:=by dsimp [B];exact div_pos (by linarith) (by positivity)
  have hh0':h0=a-B:=by
    dsimp [B]
    apply (eq_sub_iff_add_eq.mpr ?_)
    field_simp [hc.ne']
    linarith
  have hh1':m*(-1-h1)=x:=by
    dsimp [x]
    apply (eq_div_iff (by positivity)).mpr
    have H:= (eq_div_iff hm.ne').mp hh1
    linear_combination H
  have hsign1:0≤ -1-h1:=by
    apply nonneg_of_mul_nonneg_left _ hm
    rw [mul_comm,hh1']
    exact hx.le
  have hL:x^2≤m^2*(h1^2-1):=by
    rw [←hh1']
    nlinarith [mul_nonneg (sq_nonneg m) hsign1]
  have hR:a^2*(h0^2-a^2)≤(a*B)^2:=by
    rw [hh0']
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hA.le hA.le) hA.le) hB.le]
  have htpos:0<1-t:=by linarith
  have htA:0<a^2-t:=by nlinarith
  have hGap:(2*a-1)*(1-t)≤a^2-t:=by
    have hp:0<(a-1)*(a-1+2*t):=mul_pos (by linarith) (by linarith)
    nlinarith
  have hAB:a*B=x*(2*a-1):=by
    dsimp [B,x]
    ring
  have hrat: a*B/(a^2-t)≤x/(1-t):=by
    apply (div_le_div_iff₀ htA htpos).mpr
    rw [hAB]
    nlinarith [mul_le_mul_of_nonneg_left hGap hx.le]
  have hsquares:(a*B/(a^2-t))^2≤(x/(1-t))^2:=by
    apply pow_le_pow_left₀ (by positivity) hrat
  have hratio:(a*B)^2/(a^2-t)^2≤x^2/(1-t)^2:=by
    simpa only [div_pow] using hsquares
  have hcomp: a^2*(h0^2-a^2)/(a^2-t)^2≤m^2*(h1^2-1)/(1-t)^2:=
    (div_le_div_of_nonneg_right hR (sq_nonneg _)).trans (hratio.trans
      (div_le_div_of_nonneg_right hL (sq_nonneg _)))
  have hfac:0≤2*c*(a^2-1)/lam^2:=by
    have hsq:0≤a^2-1:=by nlinarith
    positivity
  have H:=mul_le_mul_of_nonneg_left hcomp hfac
  have e1:2*c*(a^2-1)/lam^2*(a^2*(h0^2-a^2)/(a^2-t)^2)=
      2*c*a^2*(a^2-1)*(h0^2-a^2)/(lam^2*(a^2-t)^2):=by field_simp [hl.ne',htA.ne']
  have e2:2*c*(a^2-1)/lam^2*(m^2*(h1^2-1)/(1-t)^2)=
      2*c*(a^2-1)*m^2*(h1^2-1)/(lam^2*(1-t)^2):=by field_simp [hl.ne',htpos.ne']
  rw [e1,e2] at H
  linarith

lemma nodeDen_remove_other (s:Finset I)(y:I→ℝ){i j:I}(hj:j∈s)(hne:i≠j):
    nodeDen s y i=(y i-y j)*nodeDen (s.erase j) y i:=by
  unfold nodeDen
  have hmem:j∈s.erase i:=mem_erase.mpr ⟨hne.symm,hj⟩
  rw [←Finset.mul_prod_erase _ _ hmem,show (s.erase i).erase j=(s.erase j).erase i by ext x;simp [and_left_comm]]

lemma nodeDen_nodal_at_removed (s:Finset I)(y:I→ℝ)(i:I):
    nodeDen s y i=(Lagrange.nodal (s.erase i) y).eval (y i):=by
  rw [Lagrange.eval_nodal,nodeDen]

theorem support_case2_residue_sum {k:ℕ}{τ σ:I}{r m c h}
    (H:SupportConditions k τ σ r m c h)(hcard:Fintype.card I=k+2)
    (t lam:ℝ)(ht:0<t)(ht1:t<1)(hl:0<lam)
    (haff:∀i,(m i:ℝ)*(r i)^3*nodeDen univ (sqNodes r) i=lam*(sqNodes r i-t)):
    ∑i∈interior τ σ,(sqNodes r τ-sqNodes r i)*slopeR c h (r i)/
      ((1-sqNodes r i)*(sqNodes r i)^2*(nodeDen (univ.erase σ) (sqNodes r) i)^2)≤0:=by
  classical
  let y:=sqNodes r
  let T:=interior τ σ
  let V:Finset I:=univ.erase σ
  let U:Finset I:=univ
  let DT:=nodeDen T y
  let DV:=nodeDen V y
  let DU:=nodeDen U y
  let N:=Lagrange.nodal T y
  let W:=Lagrange.nodal U y
  have hτσ:τ≠σ:=support_top_ne_min H
  have hTmem(i:I):i∈T↔i≠τ∧i≠σ:=by simp [T,interior,and_comm]
  have hTV:V.erase τ=T:=by ext i;simp [V,T,interior,and_comm]
  have hVτ:τ∈V:=by simp [V,hτσ]
  have hTc:T.card=k:=by
    unfold T interior
    rw [card_erase_of_mem (by simp [hτσ.symm]),card_erase_of_mem (mem_univ τ),card_univ,hcard]
    omega
  have hyσ:y σ=1:=by simp [y,sqNodes,H.minval]
  have hy0(i:I):y i≠0:=(support_sq_pos H i).ne'
  have hDT(i:I):DT i≠0:=nodeDen_ne_zero _ _ H.inj _
  have hDV(i:I):DV i≠0:=nodeDen_ne_zero _ _ H.inj _
  have hDU(i:I):DU i≠0:=nodeDen_ne_zero _ _ H.inj _
  have hN0:N.eval 0≠0:=nodal_eval_zero_ne _ _ hy0
  have hR(i:I)(hi:i∈T):h.eval (y i)=r i:=
    H.hinner i ((hTmem i).mp hi).1 ((hTmem i).mp hi).2
  obtain ⟨P,hP⟩:=square_sub_X_factor T y H.inj hy0 h H.hzero
    (fun i hi=>by rw [hR i hi];rfl)
  have hd:=square_sub_X_factor_degree T y h P H.hzero hP k H.kpos H.hdegree
  have hdeg:P.natDegree<U.card:=by simp [U,hcard];omega
  have hL:=lagrange_with_zero U y H.inj hy0 P hdeg
  have hDN(i:I)(hi:i≠σ):DU i=(y i-1)*DV i:=by
    have H:=nodeDen_remove_other U y (i:=i) (j:=σ) (by simp [U]) hi
    rw [hyσ] at H
    exact H
  have hDN'(i:I)(hi:i≠τ):DV i=(y i-y τ)*DT i:=by
    have H:=nodeDen_remove_other V y (i:=i) (j:=τ) hVτ hi
    rwa [hTV] at H
  have hTopD:DU τ=(y τ-1)*N.eval (y τ):=by
    rw [hDN τ hτσ]
    have H:=nodeDen_nodal_at_removed V y τ
    rw [hTV] at H
    exact congrArg (fun z:ℝ=>(y τ-1)*z) H
  have hMinD:DU σ=(1-y τ)*N.eval 1:=by
    have H:=nodeDen_remove_other U y (i:=σ) (j:=τ) (by simp [U]) hτσ.symm
    have H':nodeDen (U.erase τ) y σ=N.eval (y σ):=nodeDen_nodal_at_removed (U.erase τ) y σ
    rw [H',hyσ] at H
    exact H
  have hW:N.eval 0*y τ=W.eval 0:=by
    have hTv:insert τ T=V:=by
      ext i
      by_cases he:i=τ
      · subst i;simp [V,hτσ]
      · simp [T,interior,V,he,and_comm]
    have hVu:insert σ V=U:=by simp [V,U]
    have hτT:τ∉T:=by simp [hTmem]
    have hσV:σ∉V:=by simp [V]
    have h1:=Lagrange.nodal_insert_eq_nodal (v:=y) hτT
    have h2:=Lagrange.nodal_insert_eq_nodal (v:=y) hσV
    rw [hTv] at h1
    rw [hVu] at h2
    unfold W N
    rw [h2,h1]
    simp only [eval_mul,eval_sub,eval_X,eval_C,hyσ]
    ring
  let res:I→ℝ:=fun i=> -2*c*(P.eval (y i)/(y i*DU i))
  let res0:ℝ:= -2*c*(P.eval 0/W.eval 0)
  have hProd0:=square_sub_X_factor_zero T y h P H.hzero hP
  have hres0:0≤res0:=by
    have he:P.eval 0= -1/(N.eval 0):=(eq_div_iff hN0).mpr (by rw [mul_comm];exact hProd0)
    unfold res0
    rw [he,←hW]
    have hR0:-2*c*(-1/N.eval 0/(N.eval 0*y τ))=2*c/((N.eval 0)^2*y τ):=by
      field_simp [hN0,hy0 τ]
    rw [hR0]
    exact div_nonneg (by linarith [H.cpos]) (mul_nonneg (sq_nonneg _) (support_sq_pos H τ).le)
  have hInterior(i:I)(hi:i∈T):res i=
      (y τ-y i)*slopeR c h (r i)/((1-y i)*(y i)^2*(DV i)^2):=by
    have hneq: i≠τ∧i≠σ:=(hTmem i).mp hi
    have hi1:y i≠1:=by intro he;apply hneq.2;apply H.inj;exact he.trans hyσ.symm
    have hit:y i-y τ≠0:=sub_ne_zero.mpr (H.inj.ne hneq.1)
    have hi1':y i-1≠0:=sub_ne_zero.mpr hi1
    have h1i:1-y i≠0:=sub_ne_zero.mpr (Ne.symm hi1)
    have hn:=square_sub_X_factor_node T y h P hP i hi
    rw [hR i hi] at hn
    change y i*DT i*P.eval (y i)=2*r i*h.derivative.eval (y i)-1 at hn
    have hSlope:slopeR c h (r i)= -2*c*y i*DT i*P.eval (y i):=by
      unfold slopeR
      change 2*c*(1-2*r i*h.derivative.eval (y i))=_
      linear_combination 2*c*hn
    unfold res
    rw [hSlope,hDN i hneq.2,hDN' i hneq.1]
    field_simp [hy0 i,hDT i,hi1',h1i,hit]
    ring
  have hEval(i:I): (h.eval (y i))^2-y i=y i*N.eval (y i)*P.eval (y i):=by
    have E:=congrArg (Polynomial.eval (y i)) hP
    simpa only [eval_sub,eval_pow,eval_X,eval_mul,N] using E
  have htY:0<y τ-t:=by
    change 0<(r τ)^2-t
    nlinarith [H.top]
  have ht1':0<1-t:=by linarith
  have hMσ:(0:ℝ)<m σ:=by exact_mod_cast H.mpos σ
  have hAffT:DU τ=lam*(y τ-t)/(r τ)^3:=by
    apply (eq_div_iff (pow_ne_zero _ (H.nonzero τ))).mpr
    have HH:=haff τ
    rw [H.mtop,Nat.cast_one,one_mul] at HH
    change (r τ)^3*DU τ=lam*(y τ-t) at HH
    linear_combination HH
  have hAffS:DU σ= -lam*(1-t)/(m σ:ℝ):=by
    apply (eq_div_iff hMσ.ne').mpr
    have HH:=haff σ
    rw [H.minval] at HH
    change (m σ:ℝ)*(-1:ℝ)^3*DU σ=lam*(y σ-t) at HH
    rw [hyσ] at HH
    ring_nf at HH ⊢
    linarith
  have hTopRes:res τ= -2*c*(y τ)*(y τ-1)*((h.eval (y τ))^2-y τ)/(lam^2*(y τ-t)^2):=by
    have h1:N.eval (y τ)≠0:=by
      intro hn
      exact hDU τ (by rw [hTopD,hn,mul_zero])
    have hPτ:P.eval (y τ)=((h.eval (y τ))^2-y τ)/(y τ*N.eval (y τ)):=
      (eq_div_iff (mul_ne_zero (hy0 τ) h1)).mpr (by linear_combination -(hEval τ))
    unfold res
    rw [hPτ]
    have hEq:-2*c*(((h.eval (y τ))^2-y τ)/(y τ*N.eval (y τ))/(y τ*DU τ))
        = -2*c*(y τ-1)*((h.eval (y τ))^2-y τ)/((y τ)^2*(DU τ)^2):=by
      field_simp [hy0 τ,h1,hDU τ]
      rw [hTopD]
      ring
    rw [hEq,hAffT]
    have hyτ:y τ=(r τ)^2:=rfl
    rw [hyτ]
    have he:(r τ)^2-t≠0:=by exact htY.ne'
    field_simp [H.nonzero τ,hl.ne',he]
  have hMinRes:res σ=2*c*(y τ-1)*(m σ:ℝ)^2*((h.eval 1)^2-1)/(lam^2*(1-t)^2):=by
    have h1:N.eval 1≠0:=by
      intro hn
      exact hDU σ (by rw [hMinD,hn,mul_zero])
    have hEv:=hEval σ
    rw [hyσ,one_mul] at hEv
    have hPs:P.eval 1=((h.eval 1)^2-1)/(N.eval 1):=
      (eq_div_iff h1).mpr (by linear_combination -hEv)
    unfold res
    rw [hyσ,hPs,one_mul]
    have hEq:-2*c*(((h.eval 1)^2-1)/(N.eval 1)/DU σ)=
        -2*c*(1-y τ)*((h.eval 1)^2-1)/(DU σ)^2:=by
      field_simp [h1,hDU σ]
      rw [hMinD]
      ring
    rw [hEq,hAffS]
    field_simp [hl.ne',ht1'.ne',hMσ.ne']
    ring
  have hPair:0≤res σ+res τ:=by
    rw [hMinRes,hTopRes]
    have Hs:=residue_case2_scalar (r τ) c (m σ:ℝ) t lam
       (h.eval ((r τ)^2)) (h.eval 1) H.top H.cpos hMσ ht ht1 hl H.htop H.hmin
    change 0≤2*c*((r τ)^2-1)*(m σ:ℝ)^2*((h.eval 1)^2-1)/(lam^2*(1-t)^2)+
      -2*c*(r τ)^2*((r τ)^2-1)*((h.eval ((r τ)^2))^2-(r τ)^2)/(lam^2*((r τ)^2-t)^2)
    convert Hs using 1; ring
  have hAll:res0+∑i∈T,res i+res τ+res σ=0:=by
    have hE:=congrArg (fun z:ℝ=>-2*c*z) hL
    rw [mul_zero,mul_add,Finset.mul_sum] at hE
    change res0+(∑i∈U,res i)=0 at hE
    rw [←Finset.sum_erase_add _ _ (show σ∈U by simp [U])] at hE
    change res0+((∑i∈V,res i)+res σ)=0 at hE
    rw [←Finset.sum_erase_add _ _ hVτ,hTV] at hE
    linarith
  have hNeg:∑i∈T,res i≤0:=by linarith
  change ∑i∈T,(y τ-y i)*slopeR c h (r i)/((1-y i)*(y i)^2*(DV i)^2)≤0
  rw [←sum_congr rfl hInterior]
  exact hNeg

#print axioms residue_case2_scalar
#print axioms support_case2_residue_sum
end
end WangMomentSharp
