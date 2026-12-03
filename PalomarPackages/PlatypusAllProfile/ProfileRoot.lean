module
public import ProtocolData
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
@[expose] public section
open Matrix Finset Complex Set
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
namespace PlatypusPPT
namespace General
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000

variable {m:ℕ}

def excess (q:Coeff m) (l:ℝ):ℝ:=∑i:Fin m,max 0 (q i-l)
def rightRate (q:Coeff m) (l:ℝ):ℝ:=∑i:Fin m,q i*Real.log (q i/min (q i) l)
def rootGap (q:Coeff m) (l:ℝ):ℝ:=Real.log (1+l/excess q l)-rightRate q l

structure RateRoot (q:Coeff m) where
  lam:ℝ
  lam_pos:0<lam
  excess_pos:0<excess q lam
  equal_rate:Real.log (1+lam/excess q lam)=rightRate q lam

theorem excess_min_sum (q:Coeff m) (l:ℝ) (hq:probability q):
    excess q l+∑i:Fin m,min (q i) l=1:=by
  unfold excess
  rw[←Finset.sum_add_distrib,←hq.2]
  apply sum_congr rfl;intro i _
  by_cases h:q i≤l
  · rw[min_eq_left h,max_eq_left (by linarith)];ring
  · have h':l≤q i:=by linarith
    rw[min_eq_right h',max_eq_right (by linarith)];ring

theorem q_le_one{q:Coeff m}(hq:probability q) (i:Fin m):q i≤1:=by
  rw[←hq.2];exact Finset.single_le_sum (fun j _=>hq.1 j) (mem_univ i)

theorem excess_pos_of_lt{q:Coeff m}{l:ℝ}(i:Fin m) (h:l<q i):0<excess q l:=by
  unfold excess
  have h0:0<max 0 (q i-l):=lt_of_lt_of_le (by linarith) (le_max_right _ _)
  exact h0.trans_le (Finset.single_le_sum (f:=fun j:Fin m=>max 0 (q j-l)) (fun j _=>le_max_left _ _) (mem_univ i))

/-- Explicit opposite-sign brackets: q_min/4 and q_max*(1-1/(4m)).
This avoids relying on numerical root finding or asymptotic endpoints. -/
theorem rateRoot_exists{q:Coeff m}(hm:0<m) (hq:probability q) (hp:∀i,0<q i):Nonempty (RateRoot q):=by
  have hne:(Finset.univ:Finset (Fin m)).Nonempty:=⟨⟨0,hm⟩,mem_univ _⟩
  obtain ⟨i0,_,hmin⟩:=Finset.exists_min_image univ q hne
  obtain ⟨i1,_,hmax⟩:=Finset.exists_max_image univ q hne
  have hmin' (i:Fin m):q i0≤q i:=hmin i (mem_univ i)
  have hmax' (i:Fin m):q i≤q i1:=hmax i (mem_univ i)
  let lo:=q i0/4
  let hi:=q i1*(1-1/(4*(m:ℝ)))
  have hmR:(0:ℝ)<m:=by exact_mod_cast hm
  have hm1:(1:ℝ)≤m:=by exact_mod_cast (show 1≤m by omega)
  have hlo:0<lo:=div_pos (hp i0) (by norm_num)
  have hhi1:(3/4:ℝ)*q i1≤hi:=by
    unfold hi
    have h:(1:ℝ)/(4*m)≤1/4:=one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h' := mul_le_mul_of_nonneg_left (show (3/4:ℝ)≤1-1/(4*(m:ℝ)) by linarith) (hp i1).le
    simpa[mul_comm] using h' 
  have hhi2:hi<q i1:=by
    unfold hi
    have h:0<(1:ℝ)/(4*m):=by positivity
    have he:=mul_pos (hp i1) h
    nlinarith only[he]
  have horder:lo≤hi:=by unfold lo;linarith[hmin' i1,hp i0]
  have hloq (i:Fin m):lo<q i:=by unfold lo;linarith[hp i0,hmin' i]
  have hTlo:excess q lo=1-(m:ℝ)*lo:=by
    unfold excess
    calc
      _=(∑i:Fin m,(q i-lo)):=by
        apply sum_congr rfl
        intro i _
        exact max_eq_right (sub_nonneg.mpr (hloq i).le)
      _=_:=by rw[sum_sub_distrib,hq.2];simp
  have hmlo:(m:ℝ)*lo≤1/4:=by
    have h:(m:ℝ)*q i0≤1:=by
      calc
        _=∑i:Fin m,q i0:=by simp
        _≤∑i:Fin m,q i:=sum_le_sum fun i _=>hmin' i
        _=1:=hq.2
    unfold lo;nlinarith
  have hTlo':3/4≤excess q lo:=by rw[hTlo];linarith
  have hTloPos:0<excess q lo:=by linarith
  have hloBound:lo/excess q lo≤1/3:=by
    apply (div_le_iff₀ hTloPos).2
    unfold lo
    linarith[q_le_one hq i0]
  have hrightLo:Real.log 4≤rightRate q lo:=by
    calc
      _=∑i:Fin m,q i*Real.log 4:=by rw[←Finset.sum_mul,hq.2,one_mul]
      _≤_:=by
        unfold rightRate
        apply sum_le_sum;intro i _
        apply mul_le_mul_of_nonneg_left _ (hp i).le
        rw[min_eq_right (hloq i).le]
        apply Real.log_le_log (by norm_num)
        apply (le_div_iff₀ hlo).2
        unfold lo;linarith[hmin' i]
  have hGapLo:rootGap q lo<0:=by
    unfold rootGap
    have h:=Real.log_lt_log (by linarith[div_nonneg hlo.le hTloPos.le] : 0<1+lo/excess q lo)
      (by linarith : 1+lo/excess q lo<4)
    linarith
  have hhi:0<hi:=by linarith[hp i1,hhi1]
  have hThiPos:0<excess q hi:=excess_pos_of_lt i1 hhi2
  have hThi:excess q hi≤q i1/4:=by
    unfold excess
    have each (i:Fin m):max 0 (q i-hi)≤q i1/(4*m):=by
      apply max_le
      · exact div_nonneg (hp i1).le (by positivity)
      · unfold hi
        calc
          _≤q i1-q i1*(1-1/(4*(m:ℝ))):=by linarith[hmax' i]
          _=_:=by ring
    calc
      _≤∑i:Fin m,q i1/(4*m):=sum_le_sum fun i _=>each i
      _=_:=by simp;field_simp[hmR.ne']
  have hhiBound:3≤hi/excess q hi:=by apply (le_div_iff₀ hThiPos).2;linarith[hThi,hhi1]
  have hrightHi:rightRate q hi≤Real.log 2:=by
    calc
      _≤∑i:Fin m,q i*Real.log 2:=by
        unfold rightRate
        apply sum_le_sum;intro i _
        apply mul_le_mul_of_nonneg_left _ (hp i).le
        apply Real.log_le_log (div_pos (hp i) (lt_min (hp i) hhi))
        apply (div_le_iff₀ (lt_min (hp i) hhi)).2
        by_cases h:q i≤hi
        · rw[min_eq_left h];linarith[hp i]
        · rw[min_eq_right (by linarith)];linarith[hmax' i,hhi1,hp i1]
      _=_:=by rw[←Finset.sum_mul,hq.2,one_mul]
  have hGapHi:0<rootGap q hi:=by
    unfold rootGap
    have h:=Real.log_lt_log (by norm_num : 0<(2:ℝ)) (by linarith : 2<1+hi/excess q hi)
    linarith
  have hTout:=fun l (hl:l∈Set.Icc lo hi)=>excess_pos_of_lt i1 (hl.2.trans_lt hhi2)
  have htcont:Continuous (excess q):=by unfold excess;fun_prop
  have hG:ContinuousOn (rootGap q) (Set.Icc lo hi):=by
    unfold rootGap rightRate
    apply ContinuousOn.sub
    · apply ContinuousOn.log
      · exact continuousOn_const.add (continuousOn_id.div htcont.continuousOn (fun l hl=>(hTout l hl).ne'))
      · intro l hl
        exact (by have hl':0<l:=hlo.trans_le hl.1; have h:=div_pos hl' (hTout l hl);linarith : 0<1+l/excess q l).ne'
    · have hterm (i:Fin m):ContinuousOn (fun l:ℝ=>q i*Real.log (q i/min (q i) l)) (Set.Icc lo hi):=by
        apply ContinuousOn.mul continuousOn_const
        apply ContinuousOn.log
        · have hmin:Continuous (fun l:ℝ=>min (q i) l):=by fun_prop
          exact continuousOn_const.div hmin.continuousOn
            (fun l hl=>(lt_min (hp i) (hlo.trans_le hl.1)).ne')
        · intro l hl;exact (div_pos (hp i) (lt_min (hp i) (hlo.trans_le hl.1))).ne'
      have hsum (s:Finset (Fin m)):ContinuousOn (fun l:ℝ=>∑i∈s,q i*Real.log (q i/min (q i) l)) (Set.Icc lo hi):=by
        induction s using Finset.induction_on with
        | empty=>simp;exact continuousOn_const
        | @insert i s hi ih=>simp only[sum_insert hi];exact (hterm i).add ih
      exact hsum univ
  have hz:(0:ℝ)∈Set.Icc (rootGap q lo) (rootGap q hi):=⟨hGapLo.le,hGapHi.le⟩
  obtain ⟨l,hl,he⟩:=intermediate_value_Icc horder hG hz
  refine ⟨⟨l,hlo.trans_le hl.1,hTout l hl,?_⟩⟩
  unfold rootGap at he;linarith

namespace RateRoot
variable {q:Coeff m}(c:RateRoot q)
def T:ℝ:=excess q c.lam
def x:ℝ:=c.lam/c.T
def rate:ℝ:=Real.log (1+c.x)
def z:Coeff m:=fun i=>min (q i) c.lam/c.T
def logWeight:Coeff m:=fun i=>Real.log (q i/min (q i) c.lam)
theorem T_pos:0<c.T:=c.excess_pos
theorem x_pos:0<c.x:=div_pos c.lam_pos c.T_pos
theorem rate_pos:0<c.rate:=Real.log_pos (by linarith[c.x_pos])
theorem z_pos (hp:∀i,0<q i) (i:Fin m):0<c.z i:=div_pos (lt_min (hp i) c.lam_pos) c.T_pos
theorem z_le_x (i:Fin m):c.z i≤c.x:=div_le_div_of_nonneg_right (min_le_right _ _) c.T_pos.le
theorem z_active_eq (i:Fin m) (h:c.lam≤q i):c.z i=c.x:=by unfold z x;rw[min_eq_right h]
theorem tau_z (hq:probability q):tau c.z=c.T:=by
  have hh:=excess_min_sum q c.lam hq
  change c.T+∑i:Fin m,min (q i) c.lam=1 at hh
  unfold tau z
  rw[←Finset.sum_div]
  have hn:c.T≠0:=c.T_pos.ne'
  field_simp[hn] <;> linarith
theorem u_z (hq:probability q) (i:Fin m):u c.z i=min (q i) c.lam:=by
  unfold u;rw[c.tau_z hq];unfold z;field_simp[c.T_pos.ne']
theorem logWeight_nonneg (hp:∀i,0<q i) (i:Fin m):0≤c.logWeight i:=by
  unfold logWeight
  apply Real.log_nonneg
  apply (le_div_iff₀ (lt_min (hp i) c.lam_pos)).2
  simpa using min_le_left (q i) c.lam
theorem sum_logWeight:∑i:Fin m,q i*c.logWeight i=c.rate:=c.equal_rate.symm
theorem log_z_le_rate (i:Fin m) (hp:∀i,0<q i):Real.log (1+c.z i)≤c.rate:=by
  unfold rate
  exact Real.log_le_log (by linarith[c.z_pos hp i]) (by linarith[c.z_le_x i])

def a:ℝ:=1/(1+(1+c.x)*c.T/c.x)
def s:Coeff m:=fun i=>c.a*max 0 (q i-c.lam)
def b:Coeff m:=fun i=>(1+c.x)/c.x*c.s i
def S:ℝ:=c.a*c.T
def y:Coeff m:=fun i=>Real.sqrt (c.s i/c.S)

theorem a_pos:0<c.a:=by
  unfold a
  have h:0<(1+c.x)*c.T/c.x:=div_pos (mul_pos (by linarith[c.x_pos]) c.T_pos) c.x_pos
  exact one_div_pos.mpr (by linarith)
theorem s_nonneg (i:Fin m):0≤c.s i:=mul_nonneg c.a_pos.le (le_max_left _ _)
theorem b_nonneg (i:Fin m):0≤c.b i:=mul_nonneg (div_nonneg (by linarith[c.x_pos]) c.x_pos.le) (c.s_nonneg i)
theorem S_pos:0<c.S:=mul_pos c.a_pos c.T_pos
theorem s_sum:∑i:Fin m,c.s i=c.S:=by unfold s S T excess;rw[Finset.mul_sum]
theorem a_b_sum:c.a+∑i:Fin m,c.b i=1:=by
  unfold b
  rw[←Finset.mul_sum,c.s_sum]
  unfold S
  calc
    _=c.a*(1+(1+c.x)*c.T/c.x):=by ring
    _=1:=by
      unfold a
      exact one_div_mul_cancel (by
        have h:=div_pos (mul_pos (by linarith[c.x_pos] : 0<1+c.x) c.T_pos) c.x_pos
        linarith)

theorem y_sq (i:Fin m):c.y i*c.y i=c.s i/c.S:=by
  unfold y;rw[←pow_two,Real.sq_sqrt (div_nonneg (c.s_nonneg i) c.S_pos.le)]
theorem y_sum_sq:∑i:Fin m,c.y i*c.y i=1:=by
  simp_rw[c.y_sq]
  rw[←Finset.sum_div,c.s_sum,div_self c.S_pos.ne']
theorem y_nonneg (i:Fin m):0≤c.y i:=Real.sqrt_nonneg _
theorem y_le_one (i:Fin m):c.y i≤1:=by
  have h:c.y i*c.y i≤1:=by rw[←c.y_sum_sq];exact single_le_sum (fun j _=>mul_self_nonneg _) (mem_univ i)
  nlinarith[c.y_nonneg i]

theorem s_residual (i:Fin m):c.a*q i-c.s i=c.a*min (q i) c.lam:=by
  unfold s
  by_cases h:q i≤c.lam
  · rw[max_eq_left (by linarith),min_eq_left h];ring
  · have h':c.lam≤q i:=by linarith
    rw[max_eq_right (by linarith),min_eq_right h'];ring
theorem s_residual_pos (hp:∀i,0<q i) (i:Fin m):0<c.a*q i-c.s i:=by rw[c.s_residual];exact mul_pos c.a_pos (lt_min (hp i) c.lam_pos)
theorem b_sub_s (i:Fin m):c.b i-c.s i=c.s i/c.x:=by unfold b;field_simp[c.x_pos.ne']<;>ring
theorem b_zero_iff (i:Fin m):c.b i=0↔c.s i=0:=by
  unfold b
  have h:(1+c.x)/c.x≠0:=(div_pos (by linarith[c.x_pos]) c.x_pos).ne'
  simp[h]
theorem s_active (i:Fin m) (h:0<c.s i):c.lam<q i:=by
  by_contra! he
  unfold s at h
  rw[max_eq_left (by linarith),mul_zero] at h
  linarith
theorem s_le_b (i:Fin m):c.s i≤c.b i:=by
  have h:=c.b_sub_s i
  have h0:=div_nonneg (c.s_nonneg i) c.x_pos.le
  linarith
theorem s_fraction (i:Fin m):c.s i=c.b i*c.z i/(1+c.z i):=by
  by_cases h:c.s i=0
  · rw[h,(c.b_zero_iff i).2 h,zero_mul,zero_div]
  · have hp:0<c.s i:=lt_of_le_of_ne (c.s_nonneg i) (Ne.symm h)
    rw[c.z_active_eq i (c.s_active i hp).le]
    unfold b
    field_simp[c.x_pos.ne',show 1+c.x≠0 by linarith[c.x_pos]]<;>ring

theorem weighted_log_rate (hp:∀i,0<q i):
    c.a*(∑i:Fin m,q i*c.logWeight i)+∑i:Fin m,c.b i*Real.log (1+c.z i)=c.rate:=by
  rw[c.sum_logWeight]
  have h (i:Fin m):c.b i*Real.log (1+c.z i)=c.b i*c.rate:=by
    by_cases hz:c.b i=0
    · simp[hz]
    · have hs:0<c.s i:=lt_of_le_of_ne (c.s_nonneg i) (Ne.symm (fun he=>hz ((c.b_zero_iff i).2 he)))
      rw[c.z_active_eq i (c.s_active i hs).le];rfl
  simp_rw[h]
  rw[←Finset.sum_mul,←add_mul,c.a_b_sum,one_mul]

end RateRoot

#print axioms rateRoot_exists
#print axioms RateRoot.tau_z
#print axioms RateRoot.weighted_log_rate
end
end General
end PlatypusPPT
