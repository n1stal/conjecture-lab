module
public import ClarisseBloch

@[expose] public section
open Finset Matrix SongChen
open scoped BigOperators
namespace ClarisseK2
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
variable {I:Type*}[Fintype I][DecidableEq I]

def cos4:Fin 4→ℝ:= ![1,0,-1,0]
def sin4:Fin 4→ℝ:= ![0,1,0,-1]
theorem cos4_flip (s:Fin 4):cos4 (s+2)=-cos4 s:=by fin_cases s <;> norm_num [cos4]
theorem sin4_flip (s:Fin 4):sin4 (s+2)=-sin4 s:=by fin_cases s <;> norm_num [sin4]
theorem azim_circle (s:Fin 4):(cos4 s)^2+(sin4 s)^2=1:=by fin_cases s <;> norm_num [cos4,sin4]

def flipCoord (i:I):(I→Fin 4)≃(I→Fin 4):=(rotCoord i).trans (rotCoord i)
theorem flipCoord_apply (i j:I)(θ:I→Fin 4):
    flipCoord i θ j=if j=i then θ j+2 else θ j:=by
  unfold flipCoord
  simp only [Equiv.trans_apply,rotCoord_apply]
  by_cases h:j=i <;> simp [h,add_assoc,show (1:Fin 4)+1=2 by decide]

def avg4 (f:(I→Fin 4)→ℝ):ℝ:=(Fintype.card (I→Fin 4):ℝ)⁻¹*(∑θ,f θ)
theorem avg4_const (c:ℝ):avg4 (fun _ : I→Fin 4=>c)=c:=by
  have h:(Fintype.card (I→Fin 4):ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  unfold avg4
  rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc,inv_mul_cancel₀ h,one_mul]
theorem avg4_add (f g:(I→Fin 4)→ℝ):
    avg4 (fun θ=>f θ+g θ)=avg4 f+avg4 g:=by unfold avg4;rw [sum_add_distrib];ring
theorem avg4_mul (c:ℝ)(f:(I→Fin 4)→ℝ):
    avg4 (fun θ=>c*f θ)=c*avg4 f:=by unfold avg4;rw [←mul_sum];ring

theorem avg4_zero_of_flip (i:I)(f:(I→Fin 4)→ℝ)(h:∀θ,f (flipCoord i θ)=-f θ):
    avg4 f=0:=by
  have e:=Fintype.sum_equiv (flipCoord i) (fun θ=>f (flipCoord i θ)) f (fun _=>rfl)
  simp_rw [h,sum_neg_distrib] at e
  have hs:(∑θ,f θ)=0:=by linarith
  simp [avg4,hs]
theorem avg4_one_zero (i:I)(f:Fin 4→ℝ)(hf:∀s,f (s+2)=-f s):
    avg4 (fun θ=>f (θ i))=0:=by
  apply avg4_zero_of_flip i
  intro θ
  simp [flipCoord_apply,hf]
theorem avg4_pair_zero {i j:I}(hij:i≠j)(f g:Fin 4→ℝ)(hf:∀s,f (s+2)=-f s):
    avg4 (fun θ=>f (θ i)*g (θ j))=0:=by
  apply avg4_zero_of_flip i
  intro θ
  simp [flipCoord_apply,hf,Ne.symm hij,neg_mul]

/-- Independent four-point azimuth with prescribed third component. -/
def azim (z:ℝ)(s:Fin 4):Fin 3→ℝ:=
  ![Real.sqrt (1-z^2)*cos4 s,Real.sqrt (1-z^2)*sin4 s,z]
theorem azim_unit (z:ℝ)(hz:z^2≤1)(s:Fin 4):unit3 (azim z s):=by
  have hs: (Real.sqrt (1-z^2))^2=1-z^2:=Real.sq_sqrt (sub_nonneg.mpr hz)
  unfold unit3
  simp [Fin.sum_univ_three,azim,mul_pow,hs]
  have hc:=azim_circle s
  nlinarith only [congrArg (fun t:ℝ=>(1-z^2)*t) hc]

theorem azim_avg_dot {i j:I}(hne:i≠j)(z t:ℝ):
    avg4 (fun θ=>dot3 (azim z (θ i)) (azim t (θ j)))=z*t:=by
  have he:(fun θ:I→Fin 4=>dot3 (azim z (θ i)) (azim t (θ j)))=
      fun θ=>(Real.sqrt (1-z^2)*Real.sqrt (1-t^2))*
        (cos4 (θ i)*cos4 (θ j)+sin4 (θ i)*sin4 (θ j))+z*t:=by
    funext θ
    simp [dot3,azim,Fin.sum_univ_three]
    ring
  rw [he,avg4_add,avg4_mul,avg4_add,avg4_pair_zero hne cos4 cos4 cos4_flip,
    avg4_pair_zero hne sin4 sin4 sin4_flip,avg4_const]
  ring

theorem dot3_comm (n m:Fin 3→ℝ):dot3 n m=dot3 m n:=by
  unfold dot3;apply sum_congr rfl;intro k _;ring
theorem azim_avg_fixed (i:I)(n:Fin 3→ℝ)(z:ℝ):
    avg4 (fun θ=>dot3 n (azim z (θ i)))=n 2*z:=by
  have he:(fun θ:I→Fin 4=>dot3 n (azim z (θ i)))=
      fun θ=>(n 0*Real.sqrt (1-z^2))*cos4 (θ i)+
        (n 1*Real.sqrt (1-z^2))*sin4 (θ i)+n 2*z:=by
    funext θ
    simp [dot3,azim,Fin.sum_univ_three]
    ring
  rw [he,avg4_add,avg4_add,avg4_mul,avg4_mul,avg4_one_zero i cos4 cos4_flip,
    avg4_one_zero i sin4 sin4_flip,avg4_const]
  ring

#print axioms azim_unit
#print axioms azim_avg_dot
#print axioms azim_avg_fixed
end
end ClarisseK2

