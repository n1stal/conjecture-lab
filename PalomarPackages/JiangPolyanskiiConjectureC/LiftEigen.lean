module
public import LiftSpectrum
@[expose] public section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace JiangPolyanskii
open Finset Matrix
noncomputable section
variable {N:ℕ} (σ:LiftSample N)

lemma norm_pos {V:Type*} [Fintype V] (f:V→ℝ) (hn:f≠0):0<vecNorm f:=by
  classical
  unfold vecNorm
  obtain ⟨x,hx⟩:∃x,f x≠0:=by
    by_contra! h; exact hn (funext h)
  exact sum_pos' (fun _ _=>sq_nonneg _) ⟨x,mem_univ _,sq_pos_of_ne_zero hx⟩

lemma high_not_meanzero (he:∀b,Expands (blockGraph σ b) 200)
    (f:Vertex N→ℝ)(hn:f≠0)(t:ℝ)(ht:lambdaMinus<t)
    (hf:(liftGraph σ).adjMatrix ℝ *ᵥ f=t•f)
    (hF:∑w:BlockV N,blockVec f false w=0)
    (hT:∑w:BlockV N,blockVec f true w=0):False:=by
  have h:=blockwise_bound σ he f hF hT
  rw [adjForm_eq_dot,hf] at h
  have heq:f ⬝ᵥ (t•f)=t*vecNorm f:=by
    unfold dotProduct vecNorm
    rw [mul_sum]
    apply sum_congr rfl;intro w _
    change f w*(t*f w)=t*f w^2
    ring
  rw [heq] at h
  have hp:=norm_pos f hn
  have hb:=lambda_order.1
  nlinarith [mul_pos (show 0<t-1993 by linarith) hp]

def quotVec (t:ℝ):Vertex N→ℝ:=fun w=>if w.1.1 then t-2001 else 1

lemma quotient_eig (t:ℝ)(ht:t^2=4001*t-4001999):
    (liftGraph σ).adjMatrix ℝ *ᵥ quotVec (N:=N) t=t•quotVec t:=by
  ext ⟨⟨b,i⟩,x⟩
  cases b
  · rw [mulVec_false σ (quotVec t) (i,x)]
    have hF:blockVec (quotVec (N:=N) t) false=fun _=>1:=rfl
    have hT:blockVec (quotVec (N:=N) t) true=fun _=>t-2001:=rfl
    rw [hF,hT]
    simp only [Matrix.mulVec,dotProduct,mul_one]
    have hdegree:∑j:BlockV N,(blockGraph σ false).adjMatrix ℝ (i,x) j=2001:=by
      simp only [SimpleGraph.adjMatrix_apply,sum_boole]
      rw [←SimpleGraph.neighborFinset_eq_filter,SimpleGraph.card_neighborFinset_eq_degree,block_degree]
      norm_num
    rw [hdegree]
    change 2001+(t-2001)=t*1
    ring
  · rw [mulVec_true σ (quotVec t) (i,x)]
    have hF:blockVec (quotVec (N:=N) t) false=fun _=>1:=rfl
    have hT:blockVec (quotVec (N:=N) t) true=fun _=>t-2001:=rfl
    rw [hF,hT]
    simp only [Matrix.mulVec,dotProduct,←sum_mul]
    have hdegree:∑j:BlockV N,(blockGraph σ true).adjMatrix ℝ (i,x) j=2000:=by
      simp only [SimpleGraph.adjMatrix_apply,sum_boole]
      rw [←SimpleGraph.neighborFinset_eq_filter,SimpleGraph.card_neighborFinset_eq_degree,block_degree]
      norm_num
    rw [hdegree]
    change 2000*(t-2001)+1=t*(t-2001)
    nlinarith only [ht]

lemma quotVec_nonzero (hN:0<N)(t:ℝ):quotVec (N:=N) t≠0:=by
  intro h
  have hh:=congrFun h ((false,0),⟨0,hN⟩)
  change (1:ℝ)=0 at hh
  norm_num at hh

theorem upper_eig_line (hN:0<N)(he:∀b,Expands (blockGraph σ b) 200)
    (f:Vertex N→ℝ)(t:ℝ)(hn:f≠0)(hf:(liftGraph σ).adjMatrix ℝ *ᵥ f=t•f)
    (ht:lambdaMinus<t):∃ a:ℝ,f=a•quotVec lambdaPlus:=by
  let S:=∑w:BlockV N,blockVec f false w
  let T:=∑w:BlockV N,blockVec f true w
  have hEq:(2001-t)*S+T=0 ∧ S+(2000-t)*T=0:=eig_sums σ f t hf
  have hS:S≠0:=by
    intro hz
    have hT:T=0:=by have hh:=hEq.1; rw [hz,mul_zero,zero_add] at hh; exact hh
    exact high_not_meanzero σ he f hn t ht hf hz hT
  have hT:T=(t-2001)*S:=by linarith [hEq.1]
  have hquad:t^2=4001*t-4001999:=by
    have hh:(1+(2000-t)*(t-2001))*S=0:=by rw [hT] at hEq;linear_combination hEq.2
    rcases mul_eq_zero.mp hh with hh|hh
    · nlinarith only [hh]
    · exact (hS hh).elim
  have hp:t=lambdaPlus:=by
    have hsum:lambdaMinus+lambdaPlus=4001:=by unfold lambdaMinus lambdaPlus;ring
    have hprod:lambdaMinus*lambdaPlus=4001999:=by nlinarith only [lambdaMinus_quad,hsum]
    have hfac:(t-lambdaMinus)*(t-lambdaPlus)=0:=by nlinarith only [hsum,hprod,hquad,congrArg (fun x:ℝ=>t*x) hsum]
    rcases mul_eq_zero.mp hfac with h|h
    · linarith
    · linarith
  subst t
  let n:ℝ:=Fintype.card (BlockV N)
  have hn0:0<n:=by
    unfold n
    exact_mod_cast (show 0<Fintype.card (BlockV N) by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; omega)
  let a:=S/n
  let g:=f-a•quotVec (N:=N) lambdaPlus
  have hg:(liftGraph σ).adjMatrix ℝ *ᵥ g=lambdaPlus•g:=by
    unfold g
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,hf,quotient_eig σ lambdaPlus lambdaPlus_quad,smul_sub,smul_smul,smul_smul,mul_comm a lambdaPlus]
  have hF:∑w:BlockV N,blockVec g false w=0:=by
    rw [show blockVec g false=(fun w=>blockVec f false w-a*1) from funext fun _=>rfl]
    rw [sum_sub_distrib]
    simp only [mul_one,sum_const,card_univ,nsmul_eq_mul]
    change S-n*a=0
    dsimp [a]
    field_simp
    ring
  have hT':∑w:BlockV N,blockVec g true w=0:=by
    rw [show blockVec g true=(fun w=>blockVec f true w-a*(lambdaPlus-2001)) from funext fun _=>rfl]
    rw [sum_sub_distrib]
    simp only [sum_const,card_univ,nsmul_eq_mul]
    change T-n*(a*(lambdaPlus-2001))=0
    rw [hT];dsimp [a];field_simp;ring
  have hg0:g=0:=by
    by_contra hg0
    exact high_not_meanzero σ he g hg0 lambdaPlus lambda_order.2 hg hF hT'
  exact ⟨a,sub_eq_zero.mp hg0⟩

theorem lift_second (hN:0<N)(he:∀b,Expands (blockGraph σ b) 200):
    graphSecond (liftGraph σ) lambdaMinus:=by
  exact second_from_split (liftGraph σ) (quotVec lambdaPlus) (quotVec lambdaMinus)
    (quotVec_nonzero hN _) (quotVec_nonzero hN _) _ _ lambda_order.2
    (quotient_eig σ _ lambdaPlus_quad) (quotient_eig σ _ lambdaMinus_quad)
    (fun f t hf hEig ht=>upper_eig_line σ hN he f t hf hEig ht)

#print axioms lift_second
end
end JiangPolyanskii
