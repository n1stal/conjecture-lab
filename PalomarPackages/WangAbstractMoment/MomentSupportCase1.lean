module
public import MomentSupport
@[expose] public section
open Polynomial Finset BigOperators
namespace WangMomentSharp
noncomputable section
set_option linter.unusedSectionVars false
variable {I:Type*}[Fintype I][DecidableEq I]
lemma interior_card (τ σ:I)(hne:τ≠σ):
    (interior τ σ).card=Fintype.card I-2:=by
  unfold interior
  rw [card_erase_of_mem (by simp [hne.symm]),card_erase_of_mem (mem_univ τ),card_univ]
  omega
lemma mem_interior_iff (τ σ i:I):i∈interior τ σ↔i≠τ∧i≠σ:=by
  simp [interior,and_comm]
lemma interior_residue_sum {k:ℕ}{τ σ:I}{r m c h}(H:SupportConditions k τ σ r m c h)
    (s:Finset I)(hs:s.card=k+1)(hss:s⊆interior τ σ):
    ∑i∈s,slopeR c h (r i)/((sqNodes r i)^2*(nodeDen s (sqNodes r) i)^2) =
      -2*c/((Lagrange.nodal s (sqNodes r)).eval 0)^2:=by
  let y:=sqNodes r
  let D:=nodeDen s y
  let V:=Lagrange.nodal s y
  have hy0:∀i,y i≠0:=fun i=>(support_sq_pos H i).ne'
  have hD:∀i,D i≠0:=nodeDen_ne_zero s y H.inj
  have hV:V.eval 0≠0:=nodal_eval_zero_ne s y hy0
  have hR:∀i∈s,h.eval (y i)=r i:=fun i hi=>H.hinner i
    ((mem_interior_iff τ σ i).mp (hss hi)).1 ((mem_interior_iff τ σ i).mp (hss hi)).2
  obtain ⟨P,hP⟩:=square_sub_X_factor s y H.inj hy0 h H.hzero
    (fun i hi=>by rw [hR i hi];rfl)
  have hd:=square_sub_X_factor_degree s y h P H.hzero hP k H.kpos H.hdegree
  have hd':P.natDegree<s.card:=by omega
  have h0:=square_sub_X_factor_zero s y h P H.hzero hP
  have hi:=lagrange_with_zero s y H.inj hy0 P hd'
  have hterm(i:I)(hi:i∈s):
      slopeR c h (r i)/((y i)^2*(D i)^2)=-2*c*(P.eval (y i)/(y i*D i)):=by
    have hn:=square_sub_X_factor_node s y h P hP i hi
    rw [hR i hi] at hn
    unfold slopeR
    change (2*c*(1-2*r i*h.derivative.eval (y i)))/((y i)^2*(D i)^2)=_
    field_simp [hy0 i,hD i]
    change y i*D i*P.eval (y i)=_ at hn
    nlinarith only [congrArg (fun z:ℝ=>c*z) hn]
  change ∑i∈s,slopeR c h (r i)/((y i)^2*(D i)^2)=-2*c/(V.eval 0)^2
  rw [show (∑i∈s,slopeR c h (r i)/((y i)^2*(D i)^2))=
      ∑i∈s,-2*c*(P.eval (y i)/(y i*D i)) from sum_congr rfl hterm,←Finset.mul_sum]
  have hsum:∑i∈s,P.eval (y i)/(y i*D i)=1/(V.eval 0)^2:=by
    have ht:P.eval 0/(V.eval 0)= -1/(V.eval 0)^2:=by
      field_simp [hV]
      simpa [V,mul_comm] using h0
    change P.eval 0/V.eval 0+(∑i∈s,P.eval (y i)/(y i*D i)) = 0 at hi
    rw [ht,neg_div] at hi
    linarith
  rw [hsum]
  ring

theorem no_k_plus_one_interiors {k:ℕ}{τ σ:I}{r m c h}(H:SupportConditions k τ σ r m c h):
    (interior τ σ).card≤k:=by
  by_contra! hn
  obtain ⟨s,hss,hs⟩:=Finset.exists_subset_card_eq (s:=interior τ σ) (n:=k+1) (by omega)
  have hnτ:τ∉s:=by intro h;exact ((mem_interior_iff τ σ τ).mp (hss h)).1 rfl
  have hnσ:σ∉s:=by intro h;exact ((mem_interior_iff τ σ σ).mp (hss h)).2 rfl
  have hT:=support_tangent_nodal H s hs hnσ
  rw [ite_eq_right hnτ] at hT
  have hL : (∑i∈s,slopeR c h (r i)/((m i:ℝ)*(sqNodes r i)^2*(nodeDen s (sqNodes r) i)^2))≤
      ∑i∈s,slopeR c h (r i)/((sqNodes r i)^2*(nodeDen s (sqNodes r) i)^2):=by
    apply Finset.sum_le_sum
    intro i hi
    have hc:=slope_div_mult_le H i ((mem_interior_iff τ σ i).mp (hss hi)).1
      ((mem_interior_iff τ σ i).mp (hss hi)).2
    have hp:0≤(sqNodes r i)^2*(nodeDen s (sqNodes r) i)^2:=by positivity
    have hd:=div_le_div_of_nonneg_right hc hp
    simpa only [div_div, mul_assoc] using hd
  have HN:=interior_residue_sum H s hs hss
  have hnV:(Lagrange.nodal s (sqNodes r)).eval 0≠0:=
    nodal_eval_zero_ne s (sqNodes r) (fun i=>(support_sq_pos H i).ne')
  have hneg:-2*c/((Lagrange.nodal s (sqNodes r)).eval 0)^2<0:=by
    apply div_neg_of_neg_of_pos
    · linarith [H.cpos]
    · exact sq_pos_of_ne_zero hnV
  linarith [hT.trans hL]
#print axioms no_k_plus_one_interiors
end
end WangMomentSharp
