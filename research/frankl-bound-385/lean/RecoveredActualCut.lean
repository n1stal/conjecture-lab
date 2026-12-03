import RecoveredOrderGeometry
open Real
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
namespace FranklRecovery.Features
open FranklEntropy RecoveredMask Rank Scalar
variable {V:Type}[Fintype V][Nonempty V]

def physicalD {n r:ℕ}(DBase DArc:Perturbation)(i:Fin (n+r)):Perturbation:=
  if coreIndicator i then DArc else DBase
def physicalF {n r:ℕ}(i:Fin (n+r)):ℝ→ℝ:=
  if coreIndicator i then amp else fun _=>0

def localMaskScore {n r:ℕ}(P:Law V)(read:V→Fin n→Bool)(tail:V→Fin r→Bool)
    (_DBase DArc:Perturbation)(t bU bV:ℝ)(d:Fin n→Bool)(σ:Equiv.Perm (Fin n)):ℝ:=
  let tr:=traceView read d
  let post(c:Fin n→Bool):=givenLaw P tr c
  let probs(c:Fin n→Bool):=push (post c) (fullOrder read tail σ)
  (∑c,(push P tr).mass c*fibreScore (probs c) physicalF m)+
  2*t*bU*(∑i:Fin n,exposedVariance P tr (bit read i))+
  2*q*t*bV*(∑i:Fin n,∑c,(push P tr).mass c*
    ((push (post c) (bit read i)).mass false-
      diagMass (probs c) DArc ((σ.symm i).castAdd r)))

/-- Actual core random cut budget for each independent cut probability t,
with exact average over uniform native orders and Binomial cutoff size. -/
theorem actual_random_cut {n r:ℕ}(read:V→Fin n→Bool)(tail:V→Fin r→Bool)
    (hg:Function.Injective (fullOrder read tail (Equiv.refl _)))(join:V→V→V)
    (hj:∀u v i,read (join u v) i=(read u i||read v i))
    (htj:∀u v i,tail (join u v) i=(tail u i||tail v i))
    (DBase DArc:Perturbation)(delta t bU bV:ℝ)(t0:0<t)(t1:t≤1)(hv:0≤bV)
    (hBase:∀s t:ℝ,0≤s→s≤1→0≤t→t≤1→entropyDefect s t≤q*binEntropy (adaptiveZero DBase s t))
    (hArc:∀s t:ℝ,0≤s→s≤1→0≤t→t≤1→entropyDefect s t+amp s*amp t-delta≤q*binEntropy (adaptiveZero DArc s t)):
    let P:=uniformLaw V
    (∑k:Fin (n+1),mass n k t/(n.factorial:ℝ)*
      ∑σ:Equiv.Perm (Fin n),localMaskScore P read tail DBase DArc t bU bV (maskAt n k σ) σ)≤
      delta*(n:ℝ)/2+(n:ℝ)*t*(1-t)*(bU^2+q*bV^2):=by
  classical
  dsimp only
  apply random_order_budget t0.le t1
  intro s
  let P:=uniformLaw V
  let M:=bitProduct n (fun _=>bern t t0.le t1)
  let tr(d:Fin n→Bool):=traceView read d
  let g(d:Fin n→Bool):=fullOrder read tail (s d)
  let ig(d:Fin n→Bool)(i:Fin n):Fin (n+r):=(s d).symm i |>.castAdd r
  let D(d c:Fin n→Bool)(i:Fin (n+r)):=physicalD DBase DArc i
  let f(d c:Fin n→Bool)(i:Fin (n+r)):=physicalF i
  let err(d c:Fin n→Bool)(i:Fin (n+r)):ℝ:=if coreIndicator i then delta else 0
  have hgi(d:Fin n→Bool)(v:V)(i:Fin n):g d v (ig d i)=read v i:=by simp [g,ig]
  have he(d c:Fin n→Bool):(∑i,err d c i)≤delta*(n:ℝ):=by
    have E:(∑i,err d c i)=delta*(Finset.univ.filter (fun i:Fin (n+r)=>coreIndicator i=true)).card:=by
      unfold err
      rw [←Finset.sum_filter]
      simp
      ring
    rw [E,card_coreIndicator]
  have hk(d c:Fin n→Bool)(i:Fin (n+r))(a b:ℝ)(a0:0≤a)(a1:a≤1)(b0:0≤b)(b1:b≤1):
      entropyDefect a b+f d c i a*f d c i b-err d c i≤q*binEntropy (adaptiveZero (D d c i) a b):=by
    by_cases h:coreIndicator i=true
    · simpa [D,f,err,physicalD,physicalF,h] using hArc a b a0 a1 b0 b1
    · simpa [D,f,err,physicalD,physicalF,h] using hBase a b a0 a1 b0 b1
  have H:=physical_cut_budget t0 t1 read join hj g ig
    (fun d=>fullOrder_injective read tail hg (s d)) hgi
    (fun d u v i=>fullOrder_join read tail join hj htj (s d) u v i)
    D f err m q delta bU bV q_pos.le twoM.symm hv he hk
  dsimp only at H
  let A(d:Fin n→Bool):ℝ:=∑c,(push P (tr d)).mass c*
    fibreScore (push (givenLaw P (tr d) c) (g d)) physicalF m
  let U(d:Fin n→Bool):ℝ:=∑i:Fin n,exposedVariance P (tr d) (bit read i)
  let Vv(d:Fin n→Bool):ℝ:=∑i:Fin n,∑c,(push P (tr d)).mass c*
    ((push (givenLaw P (tr d) c) (bit read i)).mass false-
      diagMass (push (givenLaw P (tr d) c) (g d)) DArc (ig d i))
  have E(d c:Fin n→Bool)(i:Fin n):D d c (ig d i)=DArc:=by
    simp [D,physicalD,ig]
  simp_rw [E] at H
  have hsU:(∑i:Fin n,∑d,M.mass d*exposedVariance P (tr d) (bit read i))=
      ∑d,M.mass d*U d:=by
    unfold U
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  have hsV:(∑i:Fin n,∑d,M.mass d*∑c,(push P (tr d)).mass c*
    ((push (givenLaw P (tr d) c) (bit read i)).mass false-
      diagMass (push (givenLaw P (tr d) c) (g d)) DArc (ig d i)))=
      ∑d,M.mass d*Vv d:=by
    unfold Vv
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  change (∑d,M.mass d*A d)+
    (2*t*bU*(∑i:Fin n,∑d,M.mass d*exposedVariance P (tr d) (bit read i))-(n:ℝ)*t*(1-t)*bU^2)+
    q*(2*t*bV*(∑i:Fin n,∑d,M.mass d*∑c,(push P (tr d)).mass c*
      ((push (givenLaw P (tr d) c) (bit read i)).mass false-
      diagMass (push (givenLaw P (tr d) c) (g d)) DArc (ig d i)))-(n:ℝ)*t*(1-t)*bV^2)≤_ at H
  rw [hsU,hsV] at H
  change (∑d,M.mass d*(A d+2*t*bU*U d+2*q*t*bV*Vv d))≤_
  simp_rw [mul_add,Finset.sum_add_distrib,mul_left_comm (M.mass _),←Finset.mul_sum]
  nlinarith only [H]

#print axioms actual_random_cut
end FranklRecovery.Features
