import EntropyConditionalChainWF
import EntropyLatentProductWF
import EntropyDisintWF
open scoped BigOperators
open Real
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1400000
namespace FranklEntropy.RecoveredMask
attribute [local instance] Classical.propDecidable
variable {Ω V:Type} [Fintype Ω] [Fintype V]

/-- Independent mask entropy together with data processing at the actual
output bits. No assumption whatever that the output bits are independent
or that their law is uniform. -/
theorem product_mask_information {n:ℕ}(Q:Law Ω)(S:Ω→Fin n→Bool)(W:Ω→V)
    (read:V→Fin n→Bool)(p:Fin n→Law Bool)
    (hm:push Q S=bitProduct n p):
    (∑i:Fin n,(H (push Q (bit S i))-condH Q (bit S i) (bit (read∘W) i)))≤
      H (push Q W)-condH Q W S:=by
  have hH:H (push Q S)=∑i:Fin n,H (push Q (bit S i)):=by
    rw [hm,bitProduct_entropy]
    apply Finset.sum_congr rfl
    intro i _
    have E:push Q (bit S i)=p i:=by
      rw [←bitProduct_coordinate n p i,←hm,push_comp]
      rfl
    rw [E]
  rw [←condH_sym_information Q S W,hH,condH_native_chain n Q S W,Finset.sum_sub_distrib]
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro i _
  exact condH_reduce Q (bit S i) (fun ω=>(W ω,history S i ω)) (fun w=>read w.1 i)

theorem product_mask_information_out {n:ℕ}(Q:Law Ω)(S:Ω→Fin n→Bool)(W:Ω→V)
    (read:V→Fin n→Bool)(p:Fin n→Law Bool)
    (hm:push Q S=bitProduct n p):
    (∑i:Fin n,(H (push Q (bit (read∘W) i))-condH Q (bit (read∘W) i) (bit S i)))≤
      Real.log (Fintype.card V)-condH Q W S:=by
  have H0:=product_mask_information Q S W read p hm
  simp_rw [condH_sym_information Q (bit S _) (bit (read∘W) _)] at H0
  exact H0.trans (sub_le_sub_right (H_max (push Q W)) _)

def binCond (Q:Law Ω)(X S:Ω→Bool)(b:Bool):ℝ:=(push (givenLaw Q S b) X).mass false

theorem bool_mass_le (P:Law Bool):P.mass false≤1:=by
  have h:=P.total
  rw [Fintype.sum_bool] at h
  linarith only [h,P.nonneg true]

theorem binary_summary (Q:Law Ω)(X S:Ω→Bool)(t:ℝ)
    (st:(push Q S).mass false=t):
    (push Q X).mass false=t*binCond Q X S false+(1-t)*binCond Q X S true ∧
      condH Q X S=t*binEntropy (binCond Q X S false)+(1-t)*binEntropy (binCond Q X S true):=by
  have r:(push Q S).mass true=1-t:=by
    have z:=(push Q S).total
    rw [Fintype.sum_bool] at z
    linarith
  constructor
  · have z:=given_push_mean Q S X false
    unfold binCond
    rw [Fintype.sum_bool,st,r] at z
    linarith only [z]
  · rw [condH,joint_given_attach,CE_attach_bool,Fintype.sum_bool,st,r]
    unfold binCond
    ring

/-- The actual MI lower on any product-mask-supported finite output,
parameterized only by the independently kernel-proved scalar binary entropy
strong-concavity inequality (to keep the module dependency narrow). -/
theorem mask_entropy_bonus {n:ℕ}(Q:Law Ω)(S:Ω→Fin n→Bool)(W:Ω→V)
    (read:V→Fin n→Bool)(t:ℝ)(t0:0≤t)(t1:t≤1)
    (hm:push Q S=bitProduct n (fun _=>bern t t0 t1))
    (hstrong:∀a b:ℝ,0≤a→a≤1→0≤b→b≤1→
      2*t*(1-t)*(a-b)^2≤binEntropy (t*a+(1-t)*b)-t*binEntropy a-(1-t)*binEntropy b):
    2*t*(1-t)*(∑i:Fin n,(binCond Q (bit (read∘W) i) (bit S i) false-
      binCond Q (bit (read∘W) i) (bit S i) true)^2)+condH Q W S≤
      Real.log (Fintype.card V):=by
  have m(i:Fin n):(push Q (bit S i)).mass false=t:=by
    have e:push Q (bit S i)=bern t t0 t1:=by
      rw [←bitProduct_coordinate n (fun _=>bern t t0 t1) i,←hm,push_comp]
      rfl
    rw [e,bern_false]
  have L(i:Fin n):
      2*t*(1-t)*(binCond Q (bit (read∘W) i) (bit S i) false-
        binCond Q (bit (read∘W) i) (bit S i) true)^2≤
        H (push Q (bit (read∘W) i))-condH Q (bit (read∘W) i) (bit S i):=by
    let X:=bit (read∘W) i
    let Y:=bit S i
    let a:=binCond Q X Y false
    let b:=binCond Q X Y true
    obtain ⟨hmean,hcond⟩:=binary_summary Q X Y t (m i)
    have a0:0≤a:=(push (givenLaw Q Y false) X).nonneg false
    have a1:a≤1:=bool_mass_le _
    have b0:0≤b:=(push (givenLaw Q Y true) X).nonneg false
    have b1:b≤1:=bool_mass_le _
    change 2*t*(1-t)*(a-b)^2≤H (push Q X)-condH Q X Y
    rw [H_bool,hmean,hcond]
    have G:=hstrong a b a0 a1 b0 b1
    change 2*t*(1-t)*(a-b)^2≤binEntropy (t*a+(1-t)*b)-(t*binEntropy a+(1-t)*binEntropy b)
    linarith only [G]
  have Lsum:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset (Fin n)))=>L i)
  rw [←Finset.mul_sum] at Lsum
  have H0:=Lsum.trans (product_mask_information_out Q S W read _ hm)
  linarith only [H0]

#print axioms product_mask_information
#print axioms product_mask_information_out
#print axioms mask_entropy_bonus
end FranklEntropy.RecoveredMask
