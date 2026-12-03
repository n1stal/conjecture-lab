module
public import ObliquePullbackStability
public import CommonFactorTolerance

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo SchmidtK QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
variable {A B:Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]

/-- Actual normalized residual in the codimension-(k-1) clipped span.
If that span has a near-common-factor column system, the oblique
pullback forces the balanced free spectrum uniformly close to one hot. -/
theorem common_factor_clipped_one_hot [Nonempty A][Nonempty B]{k:ℕ}(hk:3≤k)
    (U:unitary (Mat A B))(l:A×B→ℝ)(hb:kBP k (specM U l))
    (M:Finset (A×B))(P:Matrix (A×B) M ℂ)(hp:CommonColumns P)
    (δ ζ e:ℝ)(hd:‖P-subspaceColumns U M‖≤δ)(hd1:δ<1)
    (hz:0≤ζ)(hz1:ζ<1)(hcast:(δ/(1-δ))^2≤ζ)
    (he:0≤e)(he1:e≤1)(hsmall:2*e+2*ζ<1)
    (t T S:ℝ)(tp:0<t)(Tp:0<T)(Sp:0<S)
    (hT:T=∑i∈Mᶜ,l i)(hS:S=∑i∈Mᶜ,l i^2)(heq:T=t*S)
    (hlo:1≤t^2*S)(hhi:t^2*S≤1+e):
    ∃p∈Mᶜ,(∑i∈Mᶜ,(t*l i-(if i=p then 1 else 0))^2)≤5*e+4*ζ:=by
  let Q:=subspaceColumns U M
  let C:=orthoCompProj Q
  let g(i:A×B):ℝ:=if i∈M then 0 else l i/T
  let G:=specM U g
  let H:=specM U l
  let L:=t^2*S
  have Lp:0<L:=by unfold L;positivity
  have Llo:1≤L:=hlo
  have Lhi:L≤1+e:=hhi
  have hQ:Qᴴ*Q=1:=subspaceColumns_iso U M
  have hc:C=specM U (fun i=>if i∈M then 0 else 1):=subspaceComplement_spectral U M
  have tr:G.trace.re=1:=by
    rw [specM_trace,←sum_add_sum_compl M]
    have z:(∑i∈M,g i)=0:=sum_eq_zero (fun i hi=>by simp [g,hi])
    have eq:(∑i∈Mᶜ,g i)=T/T:=by
      rw [hT,Finset.sum_div]
      apply sum_congr rfl
      intro i hi
      simp [g,mem_compl.mp hi,hT]
    rw [z,eq,zero_add,div_self Tp.ne']
  have sq:‖G‖^2=L⁻¹:=by
    rw [frob_sq_eFrob,specM_frob,←sum_add_sum_compl M]
    have z:(∑i∈M,(g i)^2)=0:=sum_eq_zero (fun i hi=>by simp [g,hi])
    have eq:(∑i∈Mᶜ,(g i)^2)=S/T^2:=by
      rw [hS,Finset.sum_div]
      apply sum_congr rfl
      intro i hi
      simp [g,mem_compl.mp hi,div_pow]
    rw [z,eq,zero_add,heq]
    unfold L
    field_simp [tp.ne',Sp.ne']
  have nb:‖G‖≤1:=by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [sq,one_pow,inv_le_one₀ Lp]
    exact Llo
  have na:1-e≤‖G‖:=by
    apply (sq_le_sq₀ (sub_nonneg.mpr he1) (norm_nonneg _)).mp
    rw [sq]
    have h:(1-e)*L≤1:=by
      have q:=mul_le_mul_of_nonneg_left Lhi (sub_nonneg.mpr he1)
      nlinarith only [q,sq_nonneg e]
    have g:(1-e)≤L⁻¹:=by rwa [←one_div,le_div_iff₀ Lp]
    nlinarith only [g,mul_nonneg he (sub_nonneg.mpr he1)]
  have support:G*C=G:=by
    unfold G
    rw [hc,specM_mul]
    congr 1
    funext i
    by_cases hi:i∈M <;> simp [g,hi]
  have expr:G=T⁻¹ •(C*H*C):=by
    unfold G H
    rw [hc,specM_mul,specM_mul,specM_real_scale]
    congr 1
    funext i
    by_cases hi:i∈M
    · simp [g,hi]
    · simp [g,hi,div_eq_mul_inv,mul_comm]
  have rel:relativeKPositive k C G:=by
    intro z hz' hr
    rw [expr,ses_smul_matrix]
    have eq:ses (C*H*C) z z=ses H z z:=by
      change linf z ((C*H*C)*ᵥz)=linf z (H*ᵥz)
      rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,hz',
        ←linf_rect_adjoint C z _,(orthoCompProj_hermitian Q).eq,hz']
    rw [eq]
    exact mul_nonneg (inv_nonneg.mpr Tp.le) (hb z hr)
  obtain ⟨p,hp'⟩:=oblique_relative_near_one hk Q P hQ hp δ ζ e hd hd1 hz hz1 hcast
    U g support rel tr nb na
  have gp:0<g p:=by linarith
  have pM:p∉M:=by
    intro hi
    have h:g p=0:=by simp [g,hi]
    exact (ne_of_gt gp) h
  have pF:p∈Mᶜ:=mem_compl.mpr pM
  have xp:t*l p=L*g p:=by
    have e1:t*T=L:=by rw [heq];unfold L;ring
    rw [←e1]
    simp only [g,ite_eq_right pM]
    field_simp [Tp.ne']
  have ge:g p≤t*l p:=by rw [xp];nlinarith only [mul_le_mul_of_nonneg_right Llo gp.le]
  have xs:(∑i∈Mᶜ,(t*l i)^2)=L:=by
    simp_rw [mul_pow,←Finset.mul_sum,←hS]
    rfl
  refine ⟨p,pF,?_⟩
  rw [single_hot_distance _ _ _ pF,xs]
  linarith only [Lhi,ge,hp']
end
end SchmidtCollar
#print axioms SchmidtCollar.common_factor_clipped_one_hot
