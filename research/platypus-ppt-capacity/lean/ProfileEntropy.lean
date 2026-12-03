module
public import ProfileRoot
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
@[expose] public section
open Finset Filter
open scoped BigOperators Topology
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

theorem excess_antitone (q:Coeff m):Antitone (excess q):=by
  intro l u hlu
  exact sum_le_sum fun i _=>max_le_max le_rfl (sub_le_sub_left hlu _)

theorem rightRate_antitone{q:Coeff m}(hp:∀i,0<q i){l u:ℝ}(hl:0<l) (hlu:l≤u):
    rightRate q u≤rightRate q l:=by
  have hu:0<u:=hl.trans_le hlu
  unfold rightRate
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hp i).le
  apply Real.log_le_log (div_pos (hp i) (lt_min (hp i) hu))
  exact div_le_div_of_nonneg_left (hp i).le (lt_min (hp i) hl) (min_le_min le_rfl hlu)

/-- The scalar threshold is unambiguous. -/
theorem rateRoot_unique{q:Coeff m}(hp:∀i,0<q i) (c d:RateRoot q):c.lam=d.lam:=by
  by_contra h
  wlog hc:c.lam<d.lam generalizing c d
  · exact this d c (Ne.symm h) (lt_of_le_of_ne (le_of_not_gt hc) (Ne.symm h))
  have hT:excess q d.lam≤excess q c.lam:=excess_antitone q hc.le
  have hx:c.lam/excess q c.lam<d.lam/excess q d.lam:=calc
    _<d.lam/excess q c.lam:=div_lt_div_of_pos_right hc c.excess_pos
    _≤_:=div_le_div_of_nonneg_left d.lam_pos.le d.excess_pos hT
  have hR:=rightRate_antitone hp c.lam_pos hc.le
  rw[←c.equal_rate,←d.equal_rate] at hR
  have he:=Real.log_lt_log (by have h:=div_pos c.lam_pos c.excess_pos;linarith : 0<1+c.lam/excess q c.lam) (by linarith : 1+c.lam/excess q c.lam<1+d.lam/excess q d.lam)
  exact (not_lt_of_ge hR) he

def xlog (x:ℝ):ℝ:=x*Real.log x
def chooseExp (n k:ℝ):ℝ:=xlog n-xlog k-xlog (n-k)

@[simp] theorem xlog_zero:xlog 0=0:=by simp[xlog]
@[simp] theorem chooseExp_zero (n:ℝ):chooseExp n 0=0:=by simp[chooseExp]
@[simp] theorem chooseExp_self (n:ℝ):chooseExp n n=0:=by simp[chooseExp]

theorem xlog_mul{a b:ℝ}(ha:0<a) (hb:0≤b):
    xlog (a*b)=a*xlog b+a*b*Real.log a:=by
  by_cases h:b=0
  · simp[h]
  · unfold xlog;rw[Real.log_mul ha.ne' h];ring

theorem chooseExp_scale{a n k:ℝ}(ha:0<a) (hk:0≤k) (hkn:k≤n):
    chooseExp (a*n) (a*k)=a*chooseExp n k:=by
  unfold chooseExp
  rw[←mul_sub,xlog_mul ha (hk.trans hkn),xlog_mul ha hk,xlog_mul ha (sub_nonneg.mpr hkn)]
  ring

theorem chooseExp_continuous:Continuous (fun p:ℝ×ℝ=>chooseExp p.1 p.2):=by
  unfold chooseExp xlog
  exact ((Real.continuous_mul_log.comp continuous_fst).sub (Real.continuous_mul_log.comp continuous_snd)).sub
    (Real.continuous_mul_log.comp (continuous_fst.sub continuous_snd))

namespace RateRoot
variable {q:Coeff m}(c:RateRoot q)

theorem residual_z (i:Fin m):c.a*q i-c.s i=c.S*c.z i:=by
  rw[c.s_residual]
  unfold S z;field_simp[c.T_pos.ne'] <;> ring

theorem aq_log_ratio (hp:∀i,0<q i) (i:Fin m):
    Real.log (c.a*q i/(c.a*q i-c.s i))=c.logWeight i:=by
  rw[c.s_residual]
  unfold logWeight
  congr 1
  field_simp[c.a_pos.ne',(lt_min (hp i) c.lam_pos).ne']

theorem chooseExp_b (hp:∀i,0<q i) (i:Fin m):
    chooseExp (c.b i) (c.s i)=c.b i*Real.log (1+c.z i)-c.s i*Real.log (c.z i):=by
  by_cases hs:c.s i=0
  · simp[hs,(c.b_zero_iff i).2 hs]
  · have hs':0<c.s i:=lt_of_le_of_ne (c.s_nonneg i) (Ne.symm hs)
    have hb:0<c.b i:=hs'.trans_le (c.s_le_b i)
    have hz:=c.z_pos hp i
    have h1:0<1+c.z i:=by linarith
    have e:=c.s_fraction i
    have er:c.b i-c.s i=c.b i/(1+c.z i):=by rw[e];field_simp[h1.ne'];ring
    have hres:0<c.b i-c.s i:=by rw[er];exact div_pos hb h1
    have hlogS:Real.log (c.s i)=Real.log (c.b i)+Real.log (c.z i)-Real.log (1+c.z i):=by
      rw[congrArg Real.log e,Real.log_div (mul_ne_zero hb.ne' hz.ne') h1.ne',Real.log_mul hb.ne' hz.ne']
    have hlogR:Real.log (c.b i-c.s i)=Real.log (c.b i)-Real.log (1+c.z i):=by
      rw[er,Real.log_div hb.ne' h1.ne']
    unfold chooseExp xlog
    rw[hlogS,hlogR]
    ring

/-- Exact local rate identity, including inactive zero-input labels. -/
theorem local_type_rate (hp:∀i,0<q i) (i:Fin m):
    chooseExp (c.b i) (c.s i)+chooseExp (c.a*q i) (c.s i)+
      c.s i*Real.log (c.y i*c.y i)
      =c.b i*Real.log (1+c.z i)+c.a*q i*c.logWeight i:=by
  rw[c.chooseExp_b hp,c.y_sq,←c.aq_log_ratio hp]
  have haq:0<c.a*q i:=mul_pos c.a_pos (hp i)
  have hr:=c.s_residual_pos hp i
  by_cases hs:c.s i=0
  · simp[hs]
  · have hs':0<c.s i:=lt_of_le_of_ne (c.s_nonneg i) (Ne.symm hs)
    have hS:=c.S_pos
    have hz:=c.z_pos hp i
    have hlogR:Real.log (c.a*q i-c.s i)=Real.log (c.S)+Real.log (c.z i):=by
      rw[c.residual_z,Real.log_mul hS.ne' hz.ne']
    unfold chooseExp xlog
    rw[Real.log_div hs hS.ne',Real.log_div haq.ne' hr.ne',hlogR]
    ring

def typeRate:ℝ:=∑i:Fin m,
    (chooseExp (c.b i) (c.s i)+chooseExp (c.a*q i) (c.s i)+c.s i*Real.log (c.y i*c.y i))

theorem typeRate_eq (hp:∀i,0<q i):c.typeRate=c.rate:=by
  unfold typeRate
  simp_rw[c.local_type_rate hp]
  rw[sum_add_distrib]
  have h:(∑i:Fin m,c.a*q i*c.logWeight i)=c.a*∑i:Fin m,q i*c.logWeight i:=by
    rw[mul_sum];exact sum_congr rfl fun i _=>by ring
  rw[h,add_comm,c.weighted_log_rate hp]

end RateRoot

/-- Integer binomial mode with weights equal to the target numerator
and denominator. No Stirling approximation is needed. -/
def weightedChoose (n k j:ℕ):ℝ:=(n.choose j:ℝ)*(k:ℝ)^j*((n-k:ℕ):ℝ)^(n-j)

theorem weightedChoose_nonneg (n k j:ℕ):0≤weightedChoose n k j:=by unfold weightedChoose;positivity

theorem weightedChoose_step{n k j:ℕ}(hj:j<n):
    ((j+1:ℕ):ℝ)*((n-k:ℕ):ℝ)*weightedChoose n k (j+1)=
      ((n-j:ℕ):ℝ)*(k:ℝ)*weightedChoose n k j:=by
  unfold weightedChoose
  have hc:((n.choose (j+1):ℝ)*((j+1:ℕ):ℝ))=(n.choose j:ℝ)*((n-j:ℕ):ℝ):=by
    exact_mod_cast Nat.choose_succ_right_eq n j
  have he:n-j=(n-(j+1))+1:=by omega
  rw[pow_succ,show ((n-k:ℕ):ℝ)^(n-j)=((n-k:ℕ):ℝ)^(n-(j+1))*((n-k:ℕ):ℝ) by rw[←pow_succ,←he]]
  calc
    _=((n.choose (j+1):ℝ)*((j+1:ℕ):ℝ))*((n-k:ℕ):ℝ)*
        ((k:ℝ)^j*(k:ℝ))*((n-k:ℕ):ℝ)^(n-(j+1)):=by ring
    _=_:=by rw[hc];ring

theorem weightedChoose_up{n k j:ℕ}(hk:k<n) (hj:j<k):
    weightedChoose n k j≤weightedChoose n k (j+1):=by
  have h:=weightedChoose_step (k:=k) (hj.trans hk)
  have hcoef:((j+1:ℕ):ℝ)*((n-k:ℕ):ℝ)≤((n-j:ℕ):ℝ)*(k:ℝ):=by
    push_cast [Nat.cast_sub (le_of_lt hk),Nat.cast_sub (le_of_lt (hj.trans hk))]
    have hj':(j:ℝ)+1≤k:=by exact_mod_cast hj
    have hn:0≤(n:ℝ):=Nat.cast_nonneg _
    have e:=mul_le_mul_of_nonneg_right hj' hn
    nlinarith only[e,show 0≤(k:ℝ) by positivity]
  have hmul:=mul_le_mul_of_nonneg_right hcoef (weightedChoose_nonneg n k j)
  have hp:0<((j+1:ℕ):ℝ)*((n-k:ℕ):ℝ):=mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk))
  exact le_of_mul_le_mul_left (hmul.trans_eq h.symm) hp

theorem weightedChoose_down{n k j:ℕ}(hk:k<n) (hkj:k≤j) (hj:j<n):
    weightedChoose n k (j+1)≤weightedChoose n k j:=by
  have h:=weightedChoose_step (k:=k) hj
  have hcoef:((n-j:ℕ):ℝ)*(k:ℝ)≤((j+1:ℕ):ℝ)*((n-k:ℕ):ℝ):=by
    push_cast [Nat.cast_sub (le_of_lt hk),Nat.cast_sub (le_of_lt hj)]
    have hkj':(k:ℝ)≤j:=by exact_mod_cast hkj
    have h0:0≤(n:ℝ):=Nat.cast_nonneg _
    have h1:=mul_le_mul_of_nonneg_right hkj' h0
    nlinarith only[h1,show (k:ℝ)≤n by exact_mod_cast hk.le]
  have hmul:=mul_le_mul_of_nonneg_right hcoef (weightedChoose_nonneg n k j)
  have hp:0<((j+1:ℕ):ℝ)*((n-k:ℕ):ℝ):=mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk))
  exact le_of_mul_le_mul_left (h.le.trans hmul) hp

theorem weightedChoose_mode{n k j:ℕ}(hk:k<n) (hj:j≤n):
    weightedChoose n k j≤weightedChoose n k k:=by
  have hup (a b:ℕ) (hab:a≤b) (hbk:b≤k):weightedChoose n k a≤weightedChoose n k b:=by
    induction hab with
    | refl=>rfl
    | @step b hab ih=>exact (ih (by omega)).trans (weightedChoose_up hk (by omega))
  have hdown (a b:ℕ) (hab:a≤b) (ha:k≤a) (hb:b≤n):weightedChoose n k b≤weightedChoose n k a:=by
    induction hab with
    | refl=>rfl
    | @step b hab ih=>exact (weightedChoose_down (j:=b) hk (ha.trans hab) (by omega)).trans (ih (by omega))
  by_cases h:j≤k
  · exact hup j k h (le_refl _)
  · exact hdown k j (by omega) (le_refl _) hj

theorem log_choose_lower (n k:ℕ) (hk:k≤n):
    Real.log (n.choose k:ℝ)≥chooseExp (n:ℝ) (k:ℝ)-Real.log ((n:ℝ)+1):=by
  have hNlog:0≤Real.log ((n:ℝ)+1):=Real.log_nonneg (by have hn:0≤(n:ℝ):=Nat.cast_nonneg _; linarith)
  by_cases h0:k=0
  · simp[h0,hNlog]
  by_cases h1:k=n
  · subst k;simp[hNlog]
  have hkn:k<n:=lt_of_le_of_ne hk h1
  have hkpos:0<k:=Nat.pos_of_ne_zero h0
  have hnpos:0<n:=hkpos.trans hkn
  have hknpos:0<n-k:=Nat.sub_pos_of_lt hkn
  have hs:(n:ℝ)^n=∑j∈range (n+1),weightedChoose n k j:=by
    have he:(n:ℝ)=(k:ℝ)+((n-k:ℕ):ℝ):=by rw[Nat.cast_sub hk];ring
    rw[he,add_pow]
    apply sum_congr rfl
    intro j _;unfold weightedChoose;ring
  have hm:(n:ℝ)^n≤((n:ℝ)+1)*weightedChoose n k k:=by
    rw[hs]
    calc
      _≤∑j∈range (n+1),weightedChoose n k k:=sum_le_sum fun j hj=>weightedChoose_mode hkn (by have h:=mem_range.mp hj;omega)
      _=_:=by simp
  have hlog:=Real.log_le_log (pow_pos (Nat.cast_pos.mpr hnpos) _) hm
  unfold weightedChoose at hlog
  have hc:0<(n.choose k:ℝ):=Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hkR:0<(k:ℝ):=Nat.cast_pos.mpr hkpos
  have hlR:0<((n-k:ℕ):ℝ):=Nat.cast_pos.mpr hknpos
  have hA:((n.choose k:ℝ)*(k:ℝ)^k*(((n-k:ℕ):ℝ))^(n-k))≠0:=
    mul_ne_zero (mul_ne_zero hc.ne' (pow_ne_zero _ hkR.ne')) (pow_ne_zero _ hlR.ne')
  rw[Real.log_pow,Real.log_mul (show (n:ℝ)+1≠0 by positivity) hA,
    Real.log_mul (mul_ne_zero hc.ne' (pow_ne_zero _ hkR.ne')) (pow_ne_zero _ hlR.ne'),
    Real.log_mul hc.ne' (pow_ne_zero _ hkR.ne'),Real.log_pow,Real.log_pow] at hlog
  unfold chooseExp xlog
  rw[Nat.cast_sub hk] at hlog
  linarith

#print axioms rateRoot_unique
#print axioms RateRoot.typeRate_eq
#print axioms log_choose_lower
end
end General
end PlatypusPPT
