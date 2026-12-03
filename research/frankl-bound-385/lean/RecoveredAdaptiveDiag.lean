import RecoveredFibreDeficit
import EntropyAdaptiveLowerWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000
namespace FranklEntropy.RecoveredMask
attribute [local instance] Classical.propDecidable

def diagMass {n:ℕ}(P:Law (Fin n→Bool))(D:Perturbation)(i:Fin n):ℝ:=
  ∑u,(histLaw P id i).mass u*((native P id i u)^2+(D.f (native P id i u))^2)

theorem adaptive_last_zero {n:ℕ}(P:Law (Fin (n+1)→Bool))(D:Fin (n+1)→Perturbation):
    (push (adaptivePair (n+1) D P) (bit (unionBits id) (Fin.last n))).mass false=
      ∑uv,(adaptivePair n (fun i=>D i.castSucc) (truncate P)).mass uv*
      adaptiveZero (D (Fin.last n)) (native P id (Fin.last n) uv.1)
        (native P id (Fin.last n) uv.2):=by
  rw [←joint_right (adaptivePair (n+1) D P) (bit (unionBits id) (Fin.last n)) truncatePairMap,
    adaptive_last_joint,rightMarg_eq_push,attach_right_mix]
  change (∑uv,(adaptivePair n (fun i=>D i.castSucc) (truncate P)).mass uv*
    (push (extendKernel (perturbKernel P (D (Fin.last n))) uv) (fun b=>b.1||b.2)).mass false)=_
  apply Finset.sum_congr rfl
  intro uv _
  rw [orPush_false]
  unfold extendKernel perturbKernel
  rw [extendKernel_perturb_falsefalse]

theorem last_diag_upper {n:ℕ}(P:Law (Fin (n+1)→Bool))(D:Fin (n+1)→Perturbation):
    (push (adaptivePair (n+1) D P) (bit (unionBits id) (Fin.last n))).mass false≤
      diagMass P (D (Fin.last n)) (Fin.last n):=by
  let R:=adaptivePair n (fun i=>D i.castSucc) (truncate P)
  let x:=native P id (Fin.last n)
  let f:ℝ→ℝ:=(D (Fin.last n)).f
  let z(u:Fin n→Bool):ℝ:=(x u)^2+(f (x u))^2
  have l:leftMarg R=histLaw P id (Fin.last n):=by
    rw [←truncate_eq_hist]
    exact adaptivePair_left _ _ _
  have r:rightMarg R=histLaw P id (Fin.last n):=by
    rw [←truncate_eq_hist]
    exact adaptivePair_right _ _ _
  rw [adaptive_last_zero]
  have h(uv:(Fin n→Bool)×(Fin n→Bool)):
      adaptiveZero (D (Fin.last n)) (x uv.1) (x uv.2)≤(z uv.1+z uv.2)/2:=by
    unfold adaptiveZero z f
    nlinarith only [sq_nonneg (x uv.1-x uv.2),sq_nonneg ((D (Fin.last n)).f (x uv.1)-(D (Fin.last n)).f (x uv.2))]
  have HS: (∑uv,R.mass uv*adaptiveZero (D (Fin.last n)) (x uv.1) (x uv.2))≤
      ∑uv,R.mass uv*((z uv.1+z uv.2)/2):=
    Finset.sum_le_sum (fun uv _=>mul_le_mul_of_nonneg_left (h uv) (R.nonneg uv))
  refine HS.trans_eq ?_
  have H1:(∑uv,R.mass uv*z uv.1)=diagMass P (D (Fin.last n)) (Fin.last n):=by
    rw [Fintype.sum_prod_type]
    simp_rw [←Finset.sum_mul]
    change (∑u,(leftMarg R).mass u*z u)=_
    rw [l]
    rfl
  have H2:(∑uv,R.mass uv*z uv.2)=diagMass P (D (Fin.last n)) (Fin.last n):=by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp_rw [←Finset.sum_mul]
    change (∑u,(rightMarg R).mass u*z u)=_
    rw [r]
    rfl
  simp only [div_eq_mul_inv,mul_add,Finset.sum_mul,Finset.sum_add_distrib,←mul_assoc] 
  rw [←Finset.sum_mul,Finset.sum_add_distrib,H1,H2]
  ring

theorem diagMass_truncate {n:ℕ}(P:Law (Fin (n+1)→Bool))(D:Perturbation)(i:Fin n):
    diagMass (truncate P) D i=diagMass P D i.castSucc:=by
  unfold diagMass
  rw [histLaw_truncate]
  simp_rw [native_truncate]
  rfl

theorem all_cores_coupled_upper (n:ℕ)(P:Law (Fin n→Bool))(D:Fin n→Perturbation)
    (i:Fin n):(push (adaptivePair n D P) (bit (unionBits id) i)).mass false≤diagMass P (D i) i:=by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ m ih=>
    refine Fin.lastCases ?_ (fun j=>?_) i
    · exact last_diag_upper _ _
    · have E:bit (unionBits id) j.castSucc=(bit (unionBits id) j)∘truncatePairMap:=rfl
      rw [E,←push_comp,adaptivePair_prefix,←diagMass_truncate P (D j.castSucc) j]
      exact ih _ _ _

#print axioms adaptive_last_zero
#print axioms all_cores_coupled_upper
end FranklEntropy.RecoveredMask
