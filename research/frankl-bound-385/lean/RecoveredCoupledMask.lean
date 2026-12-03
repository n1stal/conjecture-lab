import RecoveredPullbackPair
import RecoveredIndependentMask
open scoped BigOperators
open Real
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000
namespace FranklEntropy.RecoveredMask
attribute [local instance] Classical.propDecidable
variable {V:Type}[Fintype V][Nonempty V]

/-- Actual same-trace coherent union on the finite row support. The order g
can depend on d and the perturbation on both the mask and trace. The
diagonal debit uses the exact SAME physical response protocol. -/
theorem coupled_mask_budget {n r:ℕ}{t:ℝ}(t0:0<t)(t1:t≤1)(b:ℝ)(b0:0≤b)
    (read:V→Fin n→Bool)(join:V→V→V)(hj:∀u v i,read (join u v) i=(read u i||read v i))
    (g:(Fin n→Bool)→V→Fin r→Bool)(ig:(Fin n→Bool)→Fin n→Fin r)
    (hg:∀d,Function.Injective (g d))
    (hgi:∀d v i,g d v (ig d i)=read v i)
    (gj:∀d u v i,g d (join u v) i=(g d u i||g d v i))
    (D:(Fin n→Bool)→(Fin n→Bool)→Fin r→Perturbation)
    (hstrong:∀a b:ℝ,0≤a→a≤1→0≤b→b≤1→
        2*t*(1-t)*(a-b)^2≤binEntropy (t*a+(1-t)*b)-t*binEntropy a-(1-t)*binEntropy b):
    let P:=uniformLaw V
    let M:=bitProduct n (fun _=>bern t t0.le t1)
    let tr:=traceView read
    let post(d c:Fin n→Bool):=givenLaw P (tr d) c
    let probs(d c:Fin n→Bool):=push (post d c) (g d)
    let out(d c:Fin n→Bool):=adaptiveOut (post d c) (g d) join (D d c)
    2*t*b*(∑i:Fin n,∑d,M.mass d*∑c,(push P (tr d)).mass c*
       ((push (post d c) (bit read i)).mass false-
         diagMass (probs d c) (D d c (ig d i)) (ig d i)))-
        (n:ℝ)*t*(1-t)*b^2 ≤
      (∑d,M.mass d*∑c,(push P (tr d)).mass c*(H (post d c)-H (out d c)))/2:=by
  dsimp only
  let P:=uniformLaw V
  let M:=bitProduct n (fun _=>bern t t0.le t1)
  let tr:=traceView read
  let T(d:Fin n→Bool):=push P (tr d)
  let post(d c:Fin n→Bool):=givenLaw P (tr d) c
  let probs(d c:Fin n→Bool):=push (post d c) (g d)
  let out(d c:Fin n→Bool):=adaptiveOut (post d c) (g d) join (D d c)
  let K(d:Fin n→Bool):=mixLaw (T d) (out d)
  let s(i:Fin n):=(push P (bit read i)).mass false
  have sup(d:Fin n→Bool):∀c v,tr d v≠c→(T d).mass c*(out d c).mass v=0:=
    adaptiveOut_trace P (tr d) join (trace_join read join hj d) (g d) (hg d) (D d)
  have held(i:Fin n)(d:Fin n→Bool)(e:d i=false):
      (push (K d) (bit read i)).mass false=s i:=by
    have view:bit read i=(fun c:Fin n→Bool=>c i)∘(tr d):=by
      funext v
      simp [tr,traceView,e,bit]
    unfold s
    rw [view,←push_comp,←push_comp,show push (K d) (tr d)=T d from disjoint_mix_observation _ _ _ (sup d)]
  have ee(d:Fin n→Bool):H P-H (K d)=∑c,(T d).mass c*(H (post d c)-H (out d c)):=
    trace_fibre_deficit P (tr d) _ (sup d)
  have diag(i:Fin n)(d c:Fin n→Bool):(push (out d c) (bit read i)).mass false≤
        diagMass (probs d c) (D d c (ig d i)) (ig d i):=by
    rw [show bit read i=bit (g d) (ig d i) from funext (fun v=>(hgi d v i).symm)]
    exact adaptiveOut_diag _ _ join (gj d) _ _
  have corr(i:Fin n)(d:Fin n→Bool):
    (∑c,(T d).mass c*((push (post d c) (bit read i)).mass false-
       diagMass (probs d c) (D d c (ig d i)) (ig d i)))≤
       s i-(push (K d) (bit read i)).mass false:=by
    have hmean:=given_push_mean P (tr d) (bit read i) false
    rw [show push (K d) (bit read i)=mixLaw (T d) (fun c=>push (out d c) (bit read i)) from push_mix _ _ _]
    change _ ≤ s i-∑c,(T d).mass c*(push (out d c) (bit read i)).mass false
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    apply sub_le_sub
    · exact hmean.le
    · exact Finset.sum_le_sum (fun c _=>mul_le_mul_of_nonneg_left (diag i d c) ((T d).nonneg c))
  have M1:=M.total
  have sn(i:Fin n):∑d,M.mass d*(s i-(push (K d) (bit read i)).mass false)=
       s i-∑d,M.mass d*(push (K d) (bit read i)).mass false:=by
    simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,M1,one_mul]
  have hd:∑d,M.mass d*∑c,(T d).mass c*(H (post d c)-H (out d c))=H P-∑d,M.mass d*H (K d):=by
    simp_rw [←ee,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,M1,one_mul]
  have bound:=selected_kernel_bonus t0 t1 K read s b held hstrong
  dsimp only at bound
  change 2*t*b*(∑i:Fin n,(s i-∑d,M.mass d*(push (K d) (bit read i)).mass false))-
    (n:ℝ)*t*(1-t)*b^2+(∑d,M.mass d*H (K d))/2≤Real.log (Fintype.card V)/2 at bound
  have less:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin n) _=>
    (Finset.sum_le_sum (s:=Finset.univ) (fun d _=>mul_le_mul_of_nonneg_left (corr i d) (M.nonneg d))).trans_eq (sn i))
  have less':=mul_le_mul_of_nonneg_left less (show 0≤2*t*b by positivity)
  change 2*t*b*(∑i:Fin n,∑d,M.mass d*∑c,(T d).mass c*((push (post d c) (bit read i)).mass false-
      diagMass (probs d c) (D d c (ig d i)) (ig d i)))-(n:ℝ)*t*(1-t)*b^2≤
      (∑d,M.mass d*∑c,(T d).mass c*(H (post d c)-H (out d c)))/2
  rw [hd,show H P=Real.log (Fintype.card V) from H_uniformLaw V]
  linarith only [less',bound]

#print axioms coupled_mask_budget
end FranklEntropy.RecoveredMask
