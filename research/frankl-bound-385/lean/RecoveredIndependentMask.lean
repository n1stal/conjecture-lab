import RecoveredFibreDeficit
import EntropyMixedLowerWF
open scoped BigOperators
open Real
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2400000
namespace FranklEntropy.RecoveredMask
attribute [local instance] Classical.propDecidable
variable {V C:Type}[Fintype V][Fintype C]

def fibreUnion (P:Law V)(trace:V→C)(join:V→V→V):Law V:=
  mixLaw (push P trace) (fun c=>push (independent (givenLaw P trace c) (givenLaw P trace c))
    (fun ab=>join ab.1 ab.2))

def postZero (P:Law V)(trace:V→C)(b:V→Bool)(c:C):ℝ:=
  (push (givenLaw P trace c) b).mass false

def exposedVariance (P:Law V)(trace:V→C)(b:V→Bool):ℝ:=
  ∑c:C,(push P trace).mass c*(postZero P trace b c*(1-postZero P trace b c))

theorem single_join_zero (P:Law V)(join:V→V→V)(b:V→Bool)
    (h:∀u v,b (join u v)=(b u||b v)):
    (push (independent P P) (fun p=>b (join p.1 p.2))).mass false=(push P b).mass false^2:=by
  have e:(fun p:V×V=>b (join p.1 p.2))=(fun bc:Bool×Bool=>bc.1||bc.2)∘(fun p:V×V=>(b p.1,b p.2)):=by
    funext p
    exact h _ _
  rw [e,←push_comp,push_independent,orPush_false]
  change _*_=_^2
  ring

theorem fibre_join_zero (P:Law V)(trace:V→C)(join:V→V→V)(b:V→Bool)
    (h:∀u v,b (join u v)=(b u||b v)):
    (push (fibreUnion P trace join) b).mass false=(push P b).mass false-exposedVariance P trace b:=by
  rw [fibreUnion,push_mix]
  change (∑c:C,(push P trace).mass c*(push (push (independent (givenLaw P trace c) (givenLaw P trace c))
    (fun ab=>join ab.1 ab.2)) b).mass false)=_
  have G(c:C):(push (push (independent (givenLaw P trace c) (givenLaw P trace c))
      (fun ab=>join ab.1 ab.2)) b).mass false=(push (givenLaw P trace c) b).mass false^2:=by
    rw [push_comp]
    exact single_join_zero _ join b h
  simp_rw [G]
  have H:=given_push_mean P trace b false
  unfold exposedVariance postZero
  rw [←H,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem forced_variance_zero (P:Law V)(trace:V→C)(b:V→Bool)(z:C→Bool)
    (h:b=z∘trace):exposedVariance P trace b=0:=by
  unfold exposedVariance
  apply Finset.sum_eq_zero
  intro c _
  by_cases hc:(push P trace).mass c=0
  · rw [hc,zero_mul]
  have hzero(u:V)(hn:trace u≠c):(givenLaw P trace c).mass u=0:=
    (mul_eq_zero.mp (given_trace_support P trace c u hn)).resolve_left hc
  have pp:postZero P trace b c=(if z c=false then 1 else 0):=by
    unfold postZero
    rw [push_mass]
    unfold pushMass
    by_cases zc:z c=false
    · simp only [zc,ite_true]
      rw [←(givenLaw P trace c).total]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha:trace a=c
      · simp [h,ha,zc]
      · simp [hzero a ha]
    · simp only [zc,ite_false]
      apply Finset.sum_eq_zero
      intro a _
      by_cases ha:trace a=c
      · simp [h,ha,zc]
      · simp [hzero a ha]
  rw [pp]
  split <;> ring

def traceView {n:ℕ}(read:V→Fin n→Bool)(d:Fin n→Bool)(v:V)(i:Fin n):Bool:=
  if d i=false then read v i else false

theorem trace_join {n:ℕ}(read:V→Fin n→Bool)(join:V→V→V)
    (hj:∀a b i,read (join a b) i=(read a i||read b i))(d:Fin n→Bool):
    ∀u v,traceView read d u=traceView read d v→traceView read d (join u v)=traceView read d u:=by
  intro u v h
  funext i
  unfold traceView
  by_cases hi:d i=false
  · have H:=congrFun h i
    simp [traceView,hi] at H
    rw [ite_eq_left hi,ite_eq_left hi,hj,←H]
    simp
  · rw [ite_eq_right hi,ite_eq_right hi]

theorem mask_fibre_variance {n:ℕ}(P:Law V)(read:V→Fin n→Bool)(d:Fin n→Bool)
    (i:Fin n)(h:d i=false):exposedVariance P (traceView read d) (bit read i)=0:=by
  apply forced_variance_zero P _ _ (fun c:Fin n→Bool=>c i)
  funext v
  simp [traceView,h,bit]

variable [Nonempty V]
/-- Physical same-trace independent completion, retaining the new
mask information instead of merely bounding its entropy by log |V|. -/
theorem uniform_family_mask_independent {n:ℕ}{t:ℝ}(t0:0<t)(t1:t≤1)
    (read:V→Fin n→Bool)(join:V→V→V)(hj:∀u v i,read (join u v) i=(read u i||read v i))(b:ℝ)
    (hstrong:∀a b:ℝ,0≤a→a≤1→0≤b→b≤1→
      2*t*(1-t)*(a-b)^2≤binEntropy (t*a+(1-t)*b)-t*binEntropy a-(1-t)*binEntropy b):
    let P:=uniformLaw V
    let M:=bitProduct n (fun _=>bern t t0.le t1)
    let tr:=traceView read
    let post(d:Fin n→Bool)(c:Fin n→Bool):=givenLaw P (tr d) c
    let out(d:Fin n→Bool)(c:Fin n→Bool):=
      push (independent (post d c) (post d c)) (fun z=>join z.1 z.2)
    2*t*b*(∑i:Fin n,∑d,M.mass d*exposedVariance P (tr d) (bit read i))-
      (n:ℝ)*t*(1-t)*b^2≤
      (∑d,M.mass d*∑c,(push P (tr d)).mass c*(H (post d c)-H (out d c)))/2:=by
  dsimp only
  let P:=uniformLaw V
  let M:=bitProduct n (fun _=>bern t t0.le t1)
  let tr:=traceView read
  let K(d:Fin n→Bool):=fibreUnion P (tr d) join
  let s(i:Fin n):=(push P (bit read i)).mass false
  have val(i:Fin n)(d:Fin n→Bool):(push (K d) (bit read i)).mass false=
      s i-exposedVariance P (tr d) (bit read i):=
    fibre_join_zero P (tr d) join _ (fun u v=>hj u v i)
  have bound:=selected_kernel_bonus t0 t1 K read s b
    (fun i d h=>by rw [val,mask_fibre_variance P read d i h,sub_zero]) hstrong
  dsimp only at bound
  have ee(d:Fin n→Bool):H P-H (K d)=∑c,(push P (tr d)).mass c*
      (H (givenLaw P (tr d) c)-H (push (independent (givenLaw P (tr d) c) (givenLaw P (tr d) c))
        (fun z=>join z.1 z.2))):=
    independent_trace_deficit P (tr d) join (trace_join read join hj d)
  have E:=M.total
  have corr(i:Fin n):s i-∑d,M.mass d*(push (K d) (bit read i)).mass false=
      ∑d,M.mass d*exposedVariance P (tr d) (bit read i):=by
    simp_rw [val,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,E,one_mul]
    ring
  change 2*t*b*(∑i:Fin n,(s i-∑d,M.mass d*(push (K d) (bit read i)).mass false))-
       (n:ℝ)*t*(1-t)*b^2+(∑d,M.mass d*H (K d))/2≤Real.log (Fintype.card V)/2 at bound
  simp_rw [corr] at bound
  have hsum:(∑d,M.mass d*∑c,(push P (tr d)).mass c*
      (H (givenLaw P (tr d) c)-H (push (independent (givenLaw P (tr d) c) (givenLaw P (tr d) c))
        (fun z=>join z.1 z.2))))=H P-∑d,M.mass d*H (K d):=by
    simp_rw [←ee,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,E,one_mul]
  change _≤(∑d,M.mass d*∑c,(push P (tr d)).mass c*
      (H (givenLaw P (tr d) c)-H (push (independent (givenLaw P (tr d) c) (givenLaw P (tr d) c))
        (fun z=>join z.1 z.2))))/2
  rw [hsum,show H P=Real.log (Fintype.card V) from H_uniformLaw V]
  linarith only [bound]

#print axioms fibre_join_zero
#print axioms uniform_family_mask_independent
end FranklEntropy.RecoveredMask
