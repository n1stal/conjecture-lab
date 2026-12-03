import RecoveredGlobalScore
import RecoveredBinaryGap
open scoped BigOperators
open Real
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2400000
namespace FranklEntropy.RecoveredMask
attribute [local instance] Classical.propDecidable
variable {V:Type}[Fintype V][Nonempty V]

/-- The physical random-cut budget. Both information gains use the true
outputs of union of the actual native rows, with the same adaptive
response as in the local entropy score. -/
theorem physical_cut_budget {n r:ℕ}{t:ℝ}(t0:0<t)(t1:t≤1)
    (read:V→Fin n→Bool)(join:V→V→V)(hj:∀u v i,read (join u v) i=(read u i||read v i))
    (g:(Fin n→Bool)→V→Fin r→Bool)(ig:(Fin n→Bool)→Fin n→Fin r)
    (hg:∀d,Function.Injective (g d))
    (hgi:∀d v i,g d v (ig d i)=read v i)
    (gj:∀d u v i,g d (join u v) i=(g d u i||g d v i))
    (D:(Fin n→Bool)→(Fin n→Bool)→Fin r→Perturbation)
    (f:(Fin n→Bool)→(Fin n→Bool)→Fin r→ℝ→ℝ)
    (err:(Fin n→Bool)→(Fin n→Bool)→Fin r→ℝ)
    (m q delta bU bV:ℝ)(hq:0≤q)(hqm:q=2*m-1)(hbV:0≤bV)
    (he:∀d c,(∑i,err d c i)≤delta*(n:ℝ))
    (hk:∀d c i (s t:ℝ),0≤s→s≤1→0≤t→t≤1→
      entropyDefect s t+f d c i s*f d c i t-err d c i≤q*binEntropy (adaptiveZero (D d c i) s t)):
    let P:=uniformLaw V
    let M:=bitProduct n (fun _=>bern t t0.le t1)
    let tr:=traceView read
    let post(d c:Fin n→Bool):=givenLaw P (tr d) c
    let probs(d c:Fin n→Bool):=push (post d c) (g d)
    let A:=∑d,M.mass d*∑c,(push P (tr d)).mass c*fibreScore (probs d c) (f d c) m
    let DU:=2*t*bU*(∑i:Fin n,∑d,M.mass d*exposedVariance P (tr d) (bit read i))-
      (n:ℝ)*t*(1-t)*bU^2
    let DV:=2*t*bV*(∑i:Fin n,∑d,M.mass d*∑c,(push P (tr d)).mass c*
       ((push (post d c) (bit read i)).mass false-
         diagMass (probs d c) (D d c (ig d i)) (ig d i)))-
        (n:ℝ)*t*(1-t)*bV^2
    A+DU+q*DV≤delta*(n:ℝ)/2:=by
  dsimp only
  let P:=uniformLaw V
  let M:=bitProduct n (fun _=>bern t t0.le t1)
  let tr:=traceView read
  let T(d:Fin n→Bool):=push P (tr d)
  let post(d c:Fin n→Bool):=givenLaw P (tr d) c
  let probs(d c:Fin n→Bool):=push (post d c) (g d)
  let U(d c:Fin n→Bool):=push (independent (post d c) (post d c)) (fun z=>join z.1 z.2)
  let W(d c:Fin n→Bool):=adaptiveOut (post d c) (g d) join (D d c)
  let S(d c:Fin n→Bool):=fibreScore (probs d c) (f d c) m
  have hstrong:∀a b:ℝ,0≤a→a≤1→0≤b→b≤1→
        2*t*(1-t)*(a-b)^2≤binEntropy (t*a+(1-t)*b)-t*binEntropy a-(1-t)*binEntropy b:=
      fun a b a0 a1 b0 b1=>FranklRecovery.Mask.bit_gap ⟨t0.le,t1⟩ ⟨a0,a1⟩ ⟨b0,b1⟩
  have hu:=uniform_family_mask_independent t0 t1 read join hj bU hstrong
  have hv:=coupled_mask_budget t0 t1 bV hbV read join hj g ig hg hgi gj D hstrong
  dsimp only at hu hv
  have hlocal(d c:Fin n→Bool): S d c+(H (post d c)-H (U d c)+q*(H (post d c)-H (W d c)))/2≤delta*(n:ℝ)/2:=
    (physical_local_score (post d c) (g d) (hg d) join (gj d) (D d c) (f d c) (err d c) m q hq hqm (hk d c)).trans
      (div_le_div_of_nonneg_right (he d c) (by norm_num))
  let A:=∑d,M.mass d*∑c,(T d).mass c*S d c
  let EU:=∑d,M.mass d*∑c,(T d).mass c*(H (post d c)-H (U d c))
  let EV:=∑d,M.mass d*∑c,(T d).mass c*(H (post d c)-H (W d c))
  have hAvg:(∑d,M.mass d*∑c,(T d).mass c*
      (S d c+(H (post d c)-H (U d c)+q*(H (post d c)-H (W d c)))/2))≤delta*(n:ℝ)/2:=by
    calc
      _≤∑d,M.mass d*∑c,(T d).mass c*(delta*(n:ℝ)/2):=
        Finset.sum_le_sum (fun d _=>mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun c _=>mul_le_mul_of_nonneg_left (hlocal d c) ((T d).nonneg c))) (M.nonneg d))
      _=_:=by
        have inner(d:Fin n→Bool):∑c,(T d).mass c*(delta*(n:ℝ)/2)=delta*(n:ℝ)/2:=by
          rw [←Finset.sum_mul,(T d).total,one_mul]
        simp_rw [inner]
        rw [←Finset.sum_mul,M.total,one_mul]
  have hsum:(∑d,M.mass d*∑c,(T d).mass c*
      (S d c+(H (post d c)-H (U d c)+q*(H (post d c)-H (W d c)))/2))=A+(EU+q*EV)/2:=by
    let avg(z:(Fin n→Bool)→(Fin n→Bool)→ℝ):ℝ:=∑d,M.mass d*∑c,(T d).mass c*z d c
    have addAvg(a b:(Fin n→Bool)→(Fin n→Bool)→ℝ):
        avg (fun d c=>a d c+b d c)=avg a+avg b:=by
      unfold avg
      simp_rw [mul_add,Finset.sum_add_distrib]
      simp_rw [mul_add,Finset.sum_add_distrib]
    have mulAvg(k:ℝ)(a:(Fin n→Bool)→(Fin n→Bool)→ℝ):
        avg (fun d c=>k*a d c)=k*avg a:=by
      unfold avg
      simp_rw [mul_left_comm ((T _).mass _),←Finset.mul_sum]
      simp_rw [mul_left_comm (M.mass _),←Finset.mul_sum]
    change avg (fun d c=>S d c+(H (post d c)-H (U d c)+q*(H (post d c)-H (W d c)))/2)=
      avg S+(avg (fun d c=>H (post d c)-H (U d c))+q*avg (fun d c=>H (post d c)-H (W d c)))/2
    rw [addAvg]
    simp_rw [div_eq_inv_mul,mulAvg,addAvg,mulAvg]
  rw [hsum] at hAvg
  change _≤EU/2 at hu
  change _≤EV/2 at hv
  change A+_+q*_≤delta*(n:ℝ)/2
  have hqv:=mul_le_mul_of_nonneg_left hv hq
  linarith only [hAvg,hu,hqv]

#print axioms physical_cut_budget
end FranklEntropy.RecoveredMask
