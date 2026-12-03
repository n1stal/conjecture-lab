import RecoveredProductMaskMI
import EntropyCouplingCIDWF
open scoped BigOperators
open Real
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000
namespace FranklEntropy.RecoveredMask
attribute [local instance] Classical.propDecidable
variable {V:Type}[Fintype V]

theorem attach_right_mix {A:Type}[Fintype A](M:Law A)(K:A→Law V):
    push (attachLaw M K) Prod.snd=mixLaw M K:=by
  rw [←rightMarg_eq_push]
  apply Law.ext_mass
  funext v
  rfl

theorem attach_cond_entropy {A:Type}[Fintype A](M:Law A)(K:A→Law V):
    condH (attachLaw M K) Prod.snd Prod.fst=∑a:A,M.mass a*H (K a):=by
  have e:joint (attachLaw M K) Prod.snd Prod.fst=attachLaw M K:=by
    unfold joint
    rw [show (fun x:A×V=>(x.1,x.2))=id by funext x;cases x;rfl,push_id]
  rw [condH_eq_sub,e,←leftMarg_eq_push,attach_left,H_attach]
  ring

/-- Retained coordinate: actual per-mask preservation identifies its
conditional output marginal on the held mask bit. -/
theorem held_bin_marginal {n:ℕ}(t:ℝ)(t0:0<t)(t1:t≤1)
    (K:(Fin n→Bool)→Law V)(read:V→Fin n→Bool)(s:Fin n→ℝ)
    (held:∀i d,d i=false→(push (K d) (bit read i)).mass false=s i)
    (i:Fin n):
    let M:=bitProduct n (fun _=>bern t t0.le t1)
    let Q:=attachLaw M K
    binCond Q (bit (read∘Prod.snd) i) (bit Prod.fst i) false=s i:=by
  dsimp only
  let M:=bitProduct n (fun _=>bern t t0.le t1)
  let Q:=attachLaw M K
  let X:((Fin n→Bool)×V)→Bool:=bit (read∘Prod.snd) i
  let S:((Fin n→Bool)×V)→Bool:=bit Prod.fst i
  have hS:push Q S=bern t t0.le t1:=by
    unfold Q S bit
    rw [show (fun z:(Fin n→Bool)×V=>z.1 i)=(fun d:Fin n→Bool=>d i)∘Prod.fst from rfl,
      ←push_comp,←leftMarg_eq_push,attach_left]
    exact bitProduct_coordinate _ _ _
  have ht:(push Q S).mass false=t:=by rw [hS,bern_false]
  have hM:(push M (fun d:Fin n→Bool=>d i)).mass false=t:=by
    rw [bitProduct_coordinate _ (fun _=>bern t t0.le t1) i,bern_false]
  have hJ:(joint Q X S).mass (false,false)=t*s i:=by
    unfold joint Q X S bit
    rw [push_mass]
    unfold pushMass
    rw [Fintype.sum_prod_type]
    have E(d:Fin n→Bool):
        (∑v:V,if (d i,read v i)=(false,false) then M.mass d*(K d).mass v else 0)=
          if d i=false then M.mass d*s i else 0:=by
      by_cases hd:d i=false
      · rw [ite_eq_left hd,←held i d hd,push_mass]
        unfold pushMass
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv:read v i=false <;> simp [hd,hv,bit]
      · simp [hd]
    have Hsum:(∑d:Fin n→Bool,∑v:V,if (d i,read v i)=(false,false) then
         M.mass d*(K d).mass v else 0)=t*s i:=by
      simp_rw [E]
      have E':(∑d:Fin n→Bool,if d i=false then M.mass d*s i else 0)=
          (push M (fun d:Fin n→Bool=>d i)).mass false*s i:=by
        rw [push_mass]
        unfold pushMass
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro d _
        by_cases Hd:d i=false <;> simp [Hd]
      rw [E',hM]
    refine Eq.trans ?_ Hsum
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro v _
    by_cases H:(d i,read v i)=(false,false) <;> simp [H,attachLaw]
    -- end of signed support sum
  have hv:(push Q S).mass false≠0:=by rw [ht];exact t0.ne'
  rw [binCond,given_active_condMass Q S X false false hv]
  have H:=cond_factor (joint Q X S) false false
  rw [joint_left,ht,hJ] at H
  exact mul_left_cancel₀ t0.ne' H.symm

/-- A genuine independent mask law with any actual conditional output
kernel. The output lives in the finite family V itself; no entropy bound
for an artificial vector support is substituted. -/
theorem selected_kernel_bonus {n:ℕ}{t:ℝ}(t0:0<t)(t1:t≤1)
    (K:(Fin n→Bool)→Law V)(read:V→Fin n→Bool)(s:Fin n→ℝ)
    (b:ℝ)(held:∀i d,d i=false→(push (K d) (bit read i)).mass false=s i)
    (hstrong:∀a b:ℝ,0≤a→a≤1→0≤b→b≤1→
      2*t*(1-t)*(a-b)^2≤binEntropy (t*a+(1-t)*b)-t*binEntropy a-(1-t)*binEntropy b):
    let M:=bitProduct n (fun _=>bern t t0.le t1)
    2*t*b*(∑i:Fin n,(s i-∑d,M.mass d*(push (K d) (bit read i)).mass false))-
      (n:ℝ)*t*(1-t)*b^2+(∑d,M.mass d*H (K d))/2≤Real.log (Fintype.card V)/2:=by
  dsimp only
  let M:=bitProduct n (fun _=>bern t t0.le t1)
  let Q:=attachLaw M K
  have hM:push Q Prod.fst=M:=by rw [←leftMarg_eq_push];exact attach_left _ _
  have HH:=mask_entropy_bonus Q Prod.fst Prod.snd read t t0.le t1 hM hstrong
  rw [attach_cond_entropy] at HH
  let a(i:Fin n):=binCond Q (bit (read∘Prod.snd) i) (bit Prod.fst i) false
  let c(i:Fin n):=binCond Q (bit (read∘Prod.snd) i) (bit Prod.fst i) true
  have hhold(i:Fin n):a i=s i:=held_bin_marginal t t0 t1 K read s held i
  have hm(i:Fin n):(push Q (bit Prod.fst i)).mass false=t:=by
    rw [show bit Prod.fst i=(fun d:Fin n→Bool=>d i)∘Prod.fst from rfl,←push_comp,hM,
      bitProduct_coordinate _ (fun _=>bern t t0.le t1) i,bern_false]
  have hshift(i:Fin n):s i-∑d,M.mass d*(push (K d) (bit read i)).mass false=
      (1-t)*(a i-c i):=by
    have H0:push Q (bit (read∘Prod.snd) i)=mixLaw M (fun d=>push (K d) (bit read i)):=by
      rw [show bit (read∘Prod.snd) i=(bit read i)∘Prod.snd from rfl,
        ←push_comp,attach_right_mix,push_mix]
    have H1: (push Q (bit (read∘Prod.snd) i)).mass false=
        ∑d,M.mass d*(push (K d) (bit read i)).mass false:=by rw [H0];rfl
    have H2: (push Q (bit (read∘Prod.snd) i)).mass false=t*a i+(1-t)*c i:=
      (binary_summary Q _ _ t (hm i)).1
    rw [←H1,H2,←hhold]
    ring
  have hlocal(i:Fin n):
      2*t*b*(s i-∑d,M.mass d*(push (K d) (bit read i)).mass false)-t*(1-t)*b^2≤
        t*(1-t)*(a i-c i)^2:=by
    rw [hshift]
    have Z:=mul_nonneg (mul_nonneg t0.le (sub_nonneg.mpr t1)) (sq_nonneg (a i-c i-b))
    nlinarith only [Z]
  have hsum:=Finset.sum_le_sum (fun i (_:i∈(Finset.univ:Finset (Fin n)))=>hlocal i)
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  change 2*t*(1-t)*(∑i:Fin n,(a i-c i)^2)+_≤_ at HH
  change 2*t*b*(∑i:Fin n,(s i-∑d,M.mass d*(push (K d) (bit read i)).mass false))-
      (n:ℝ)*t*(1-t)*b^2+_≤_
  rw [Finset.sum_sub_distrib]
  nlinarith only [hsum,HH]

#print axioms held_bin_marginal
#print axioms selected_kernel_bonus
end FranklEntropy.RecoveredMask
