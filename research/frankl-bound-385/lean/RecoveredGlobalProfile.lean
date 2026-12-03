import RecoveredProfileBounds
open Real
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
namespace FranklRecovery.Features
open FranklEntropy Scalar

def nativeProfile {r:ℕ}(P:Law (Fin r→Bool))(i:Fin r):Profile:=
  actualProfile (histLaw P id i) (native P id i)

@[simp] theorem nativeProfile_s {r:ℕ}(P:Law (Fin r→Bool))(i:Fin r):
    (nativeProfile P i).s=nativeMu P i:=rfl
@[simp] theorem nativeProfile_e {r:ℕ}(P:Law (Fin r→Bool))(i:Fin r):
    (nativeProfile P i).e=nativeH P i:=rfl
@[simp] theorem nativeProfile_D {r:ℕ}(P:Law (Fin r→Bool))(i:Fin r):
    (nativeProfile P i).defect=nativeDefect P i:=rfl
@[simp] theorem nativeProfile_B {r:ℕ}(P:Law (Fin r→Bool))(i:Fin r):
    (nativeProfile P i).amp=nativeFeatureMean P i amp:=rfl
@[simp] theorem nativeProfile_T {r:ℕ}(P:Law (Fin r→Bool))(i:Fin r):
    (nativeProfile P i).knot=nativeFeatureMean P i T:=rfl
@[simp] theorem nativeProfile_ph {r:ℕ}(P:Law (Fin r→Bool))(i:Fin r):
    (nativeProfile P i).p=nativeFeatureMean P i ph:=rfl

def Profile.tailBase (X:Profile):ℝ:=
  lam*((2*X.s-1)*X.e-X.defect)+
    mu*(Q*X.p^2-X.defect-2*(m-X.s)*X.e)

def nativeGlobal {r:ℕ}(P:Law (Fin r→Bool))(core:Fin r→Bool)(i:Fin r):ℝ:=
  if core i then (nativeProfile P i).base else (nativeProfile P i).tailBase

theorem nativeFeatureMean_scale {r:ℕ}(P:Law (Fin r→Bool))(i:Fin r)(c:ℝ)(f:ℝ→ℝ):
    nativeFeatureMean P i (fun x=>c*f x)=c*nativeFeatureMean P i f:=by
  unfold nativeFeatureMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Full global budget from an actual uniform family of rows. The two
core offers use the best native profile choice, the tail uses baseline.
Every selected adaptive joint law has the correct full row marginals. -/
theorem global_profile_budget {V:Type}[Fintype V][Nonempty V]{r:ℕ}
    (g:V→Fin r→Bool)(hg:Function.Injective g)(join:V→V→V)
    (hj:∀a b i,g (join a b) i=(g a i||g b i))
    (core:Fin r→Bool)(DBase DT DA:Perturbation)(delta:ℝ)(hd0:0≤delta)
    (hBase:∀s t:ℝ,0≤s→s≤1→0≤t→t≤1→Q*ph s*ph t≤q*binEntropy (adaptiveZero DBase s t))
    (hT:∀s t:ℝ,0≤s→s≤1→0≤t→t≤1→Q*T s*T t≤q*binEntropy (adaptiveZero DT s t))
    (hA:∀s t:ℝ,0≤s→s≤1→0≤t→t≤1→entropyDefect s t+amp s*amp t-delta≤q*binEntropy (adaptiveZero DA s t)):
    let P:=push (uniformLaw V) g
    (∑i:Fin r,nativeGlobal P core i)≤mu*delta*(Finset.univ.filter (fun i:Fin r=>core i=true)).card:=by
  classical
  dsimp only
  let U:=uniformLaw V
  let P:=push U g
  let X(i:Fin r):=nativeProfile P i
  let chooseA(i:Fin r):Prop:=core i=true ∧ Q*(X i).knot^2-(X i).defect≤(X i).amp^2
  let D(i:Fin r):Perturbation:=if chooseA i then DA else if core i then DT else DBase
  let c(i:Fin r):ℝ:=if chooseA i then 1 else 0
  let err(i:Fin r):ℝ:=if core i then delta else 0
  let f(i:Fin r):ℝ→ℝ:=if chooseA i then amp else if core i then (fun x=>sqrt Q*T x) else (fun x=>sqrt Q*ph x)
  let gain(i:Fin r):ℝ:=if core i then max ((X i).amp^2) (Q*(X i).knot^2-(X i).defect) else
      Q*(X i).p^2-(X i).defect
  have Q0:0≤Q:=mul_nonneg q_pos.le (log_nonneg (by norm_num))
  have hk:∀i (s t:ℝ),0≤s→s≤1→0≤t→t≤1→
      c i*entropyDefect s t+f i s*f i t-err i≤q*binEntropy (adaptiveZero (D i) s t):=by
    intro i s t s0 s1 t0 t1
    by_cases ha:chooseA i
    · simp only [c,f,D,err,ha,ite_true,one_mul,show core i=true from ha.1]
      exact hA s t s0 s1 t0 t1
    · by_cases hcore:core i=true
      · simp only [c,f,D,err,ha,hcore,ite_true,ite_false,zero_mul,zero_add]
        have E:sqrt Q*T s*(sqrt Q*T t)=Q*T s*T t:=by
          have H:=sq_sqrt Q0
          linear_combination (T s*T t)*H
        rw [E]
        exact (sub_le_self _ hd0).trans (hT s t s0 s1 t0 t1)
      · simp [c,f,D,err,ha,hcore]
        have E:sqrt Q*ph s*(sqrt Q*ph t)=Q*ph s*ph t:=by
          have H:=sq_sqrt Q0
          linear_combination (ph s*ph t)*H
        rw [E]
        exact hBase s t s0 s1 t0 t1
  have hG:∀i,nativeDefect P i+gain i≤c i*nativeDefect P i+(nativeFeatureMean P i (f i))^2:=by
    intro i
    by_cases ha:chooseA i
    · have H:Q*(X i).knot^2-(X i).defect≤(X i).amp^2:=ha.2
      simp only [c,gain,f,ha,ha.1,ite_true,max_eq_left H,one_mul]
      rfl
    · by_cases hcore:core i=true
      · have H:(X i).amp^2≤Q*(X i).knot^2-(X i).defect:=by
          have H':¬ Q*(X i).knot^2-(X i).defect≤(X i).amp^2:=fun h=>ha ⟨hcore,h⟩
          exact (lt_of_not_ge H').le
        simp only [c,gain,f,ha,hcore,ite_true,ite_false,max_eq_right H,zero_mul,zero_add]
        rw [nativeFeatureMean_scale,mul_pow,sq_sqrt Q0]
        change nativeDefect P i+(Q*(X i).knot^2-(X i).defect)≤Q*(X i).knot^2
        rw [show (X i).defect=nativeDefect P i from rfl]
        linarith
      · simp [c,gain,f,ha,hcore]
        rw [nativeFeatureMean_scale,mul_pow,sq_sqrt Q0]
        change nativeDefect P i+(Q*(X i).p^2-(X i).defect)≤Q*(X i).p^2
        rw [show (X i).defect=nativeDefect P i from rfl]
        linarith
  have hU:H (push (independent P P) (unionBits id))≤H P:=by
    rw [←independent_push_join U g join hj,H_push_inj _ hg,H_push_inj _ hg]
    rw [show H U=log (Fintype.card V) from H_uniformLaw V]
    exact H_max _
  have hV:H (push (adaptivePair r D P) (unionBits id))≤H P:=by
    rw [←RecoveredMask.adaptiveOut_entropy U g hg join hj D,H_push_inj _ hg]
    rw [show H U=log (Fintype.card V) from H_uniformLaw V]
    exact H_max _
  have c0(i:Fin r):0≤c i:=by unfold c;split <;> norm_num
  have HI:=native_independent_score_upper P hU
  have HG:=native_global_gain_upper P D c err gain f m q q_pos.le twoM.symm c0 hk hG hU hV
  have hl:0≤lam:=by norm_num [lam]
  have hm:0≤mu:=by norm_num [mu]
  have H1:=mul_le_mul_of_nonneg_left HI hl
  have H2:=mul_le_mul_of_nonneg_left HG hm
  have sumerr:(∑i,err i)=delta*(Finset.univ.filter (fun i:Fin r=>core i=true)).card:=by
    unfold err
    rw [←Finset.sum_filter]
    simp
    ring
  rw [sumerr] at H2
  have point(i:Fin r):nativeGlobal P core i=
      lam*nativeIndependentScore P i+mu*(gain i-2*(m-nativeMu P i)*nativeH P i):=by
    unfold nativeGlobal nativeIndependentScore
    by_cases hc:core i=true <;>
      simp [hc,gain,X,Profile.base,Profile.tailBase]
  change (∑i,nativeGlobal P core i)≤_
  simp_rw [point,Finset.sum_add_distrib,←Finset.mul_sum]
  linarith only [H1,H2]

#print axioms global_profile_budget
end FranklRecovery.Features
