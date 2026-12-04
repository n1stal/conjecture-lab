module
public import FPIBasins
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section
open scoped BigOperators Nat
open Finset
namespace A38FPI
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1000
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section

def Q : ℤ := 10^700
def val (a:ℤ) : ℝ := (a:ℝ)/(Q:ℝ)

theorem Q_pos : 0<Q := by decide
theorem Qr_pos : 0<(Q:ℝ) := by exact_mod_cast Q_pos
theorem Qr_big : (10^20:ℝ)<(Q:ℝ) := by
  exact_mod_cast (show (10:ℤ)^20<Q by decide)
@[simp] theorem val_zero : val 0=0 := by simp [val]
@[simp] theorem val_Q : val Q=1 := by unfold val; exact div_self Qr_pos.ne'
theorem val_add (a b:ℤ) : val (a+b)=val a+val b := by
  unfold val;push_cast;ring
theorem val_sub (a b:ℤ) : val (a-b)=val a-val b := by
  unfold val;push_cast;ring

/-- Exact Euclidean integer division truncation bound, for a positive divisor. -/
theorem ediv_error (a b:ℤ) (hb:0<b) :
    |((a/b:ℤ):ℝ)-(a:ℝ)/(b:ℝ)|≤1 := by
  have hb':0<(b:ℝ):=by exact_mod_cast hb
  have h1:((a/b:ℤ):ℝ)*(b:ℝ)≤(a:ℝ):=by
    exact_mod_cast Int.ediv_mul_le a (ne_of_gt hb)
  have h2:(a:ℝ)-(b:ℝ)<((a/b:ℤ):ℝ)*(b:ℝ):=by
    exact_mod_cast Int.lt_ediv_mul a hb
  have hle:= (le_div_iff₀ hb').mpr h1
  have hlt:= (div_lt_iff₀ hb').mpr h2
  have he:((a:ℝ)-(b:ℝ))/(b:ℝ)=(a:ℝ)/(b:ℝ)-1:=by field_simp [hb'.ne']
  rw [he] at hlt
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith

theorem val_ediv_error (a b:ℤ) (hb:0<b) :
    |val (a/b)-(a:ℝ)/(b:ℝ)/(Q:ℝ)|≤1/(Q:ℝ) := by
  unfold val
  rw [show ((a/b:ℤ):ℝ)/(Q:ℝ)-(a:ℝ)/(b:ℝ)/(Q:ℝ)=
    (((a/b:ℤ):ℝ)-(a:ℝ)/(b:ℝ))/(Q:ℝ) by ring,abs_div,abs_of_pos Qr_pos]
  exact div_le_div_of_nonneg_right (ediv_error a b hb) Qr_pos.le

/-- Real sine/cosine Taylor terms with parity delta=0/1. -/
def realTerm (δ k:ℕ) (x:ℝ) : ℝ :=
  (-1:ℝ)^k*x^(2*k+δ)/((2*k+δ).factorial:ℝ)
def termDen (δ k:ℕ) : ℤ := ((2*k+δ+1)*(2*k+δ+2):ℕ)

theorem termDen_ge (δ k:ℕ) : (2:ℤ)≤termDen δ k := by
  unfold termDen
  exact_mod_cast (Nat.mul_le_mul (by omega:1≤2*k+δ+1) (by omega:2≤2*k+δ+2))
theorem termDen_pos (δ k:ℕ) : 0<termDen δ k :=by linarith [termDen_ge δ k]
theorem termDen_rpos (δ k:ℕ) : 0<(termDen δ k:ℝ):=by exact_mod_cast termDen_pos δ k

theorem realTerm_succ (δ k:ℕ) (x:ℝ) :
    realTerm δ (k+1) x= -realTerm δ k x*x^2/(termDen δ k:ℝ) := by
  have hi:2*(k+1)+δ=(2*k+δ)+2:=by omega
  have hp:x^(2*(k+1)+δ)=x^(2*k+δ)*x^2:=by rw [hi,pow_add]
  have hf:((2*(k+1)+δ).factorial:ℝ)=
      (termDen δ k:ℝ)*((2*k+δ).factorial:ℝ):=by
    rw [hi,show (2*k+δ)+2=(2*k+δ+1)+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
    unfold termDen
    push_cast
    ring
  unfold realTerm
  rw [pow_succ (-1:ℝ),hp,hf]
  have hfac:((2*k+δ).factorial:ℝ)≠0:=by positivity
  field_simp [hfac,(termDen_rpos δ k).ne'] <;> ring

theorem termDen_ge6 (δ k:ℕ) (hk:6≤k) : (182:ℤ)≤termDen δ k := by
  unfold termDen
  exact_mod_cast (Nat.mul_le_mul (by omega:13≤2*k+δ+1) (by omega:14≤2*k+δ+2))

theorem sq_le_sixtyfour (x:ℝ) (hx:|x|≤8) : x^2≤64 := by
  obtain ⟨h1,h2⟩:=abs_le.mp hx
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0≤8+x by linarith)]

theorem multiplier_large (δ k:ℕ) (x:ℝ) (hx:|x|≤8) :
    0≤x^2/(termDen δ k:ℝ) ∧ x^2/(termDen δ k:ℝ)≤32 := by
  have hd:=termDen_rpos δ k
  have hd2:(2:ℝ)≤(termDen δ k:ℝ):=by exact_mod_cast termDen_ge δ k
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ hd]
  linarith [sq_le_sixtyfour x hx]

theorem multiplier_half_late (δ k:ℕ) (hk:6≤k) (x:ℝ) (hx:|x|≤8) :
    x^2/(termDen δ k:ℝ)≤1/2 := by
  have hd:=termDen_rpos δ k
  have hd2:(182:ℝ)≤(termDen δ k:ℝ):=by exact_mod_cast termDen_ge6 δ k hk
  rw [div_le_iff₀ hd]
  linarith [sq_le_sixtyfour x hx]

theorem term_abs_halves_late (δ k:ℕ) (hk:6≤k) (x:ℝ) (hx:|x|≤8) :
    |realTerm δ (k+1) x|≤|realTerm δ k x| /2 := by
  rw [realTerm_succ]
  have hm:=multiplier_large δ k x hx
  rw [show -realTerm δ k x*x^2/(termDen δ k:ℝ)=
    (-realTerm δ k x)*(x^2/(termDen δ k:ℝ)) by ring,
    abs_mul,abs_neg,abs_of_nonneg hm.1]
  exact (mul_le_mul_of_nonneg_left (multiplier_half_late δ k hk x hx) (abs_nonneg _)).trans_eq (by ring)

theorem term_abs_bound_large (δ k:ℕ) (x:ℝ) (hx:|x|≤8) :
    |realTerm δ k x|≤(8:ℝ)^(2*k+δ)/((2*k+δ).factorial:ℝ) := by
  unfold realTerm
  rw [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_pow,
    abs_of_nonneg (by positivity:0≤((2*k+δ).factorial:ℝ))]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity)

def trigReal (δ:ℕ) (x:ℝ) : ℝ := if δ=0 then Real.cos x else Real.sin x

theorem trig_series (δ:ℕ) (hδ:δ≤1) (x:ℝ) :
    HasSum (fun k:ℕ=>realTerm δ k x) (trigReal δ x) := by
  interval_cases δ
  · simpa [realTerm,trigReal] using Real.hasSum_cos x
  · simpa [realTerm,trigReal] using Real.hasSum_sin x

theorem tail_factorial_large (δ:ℕ) (hδ:δ≤1) :
    (2:ℝ)*(Q:ℝ)*(8:ℝ)^(602+δ)<((602+δ).factorial:ℝ) := by
  interval_cases δ
  · exact_mod_cast (by decide : (2:ℤ)*Q*(8:ℤ)^602<(Nat.factorial 602:ℤ))
  · exact_mod_cast (by decide : (2:ℤ)*Q*(8:ℤ)^603<(Nat.factorial 603:ℤ))

/-- The actual infinite trigonometric series has an absolute geometric
tail after term 300, even for all arguments with |x| <= 8. -/
theorem taylor_tail_large (δ:ℕ) (hδ:δ≤1) (x:ℝ) (hx:|x|≤8) :
    |trigReal δ x-(∑ j∈Finset.range 301,realTerm δ j x)|≤1/(Q:ℝ) := by
  let C:ℝ:=(8:ℝ)^(602+δ)/((602+δ).factorial:ℝ)
  have hC:0≤C:=by dsimp [C];positivity
  have htail:∀ n:ℕ, |realTerm δ (n+301) x|≤(1/2:ℝ)^n*C := by
    intro n
    induction n with
    | zero=>simpa [C] using term_abs_bound_large δ 301 x hx
    | succ n ih=>
      rw [show n+1+301=(n+301)+1 by omega]
      calc
        _ ≤ |realTerm δ (n+301) x| /2:=term_abs_halves_late _ _ (by omega) _ hx
        _ ≤ ((1/2:ℝ)^n*C)/2:=div_le_div_of_nonneg_right ih (by norm_num)
        _ = _:=by rw [pow_succ];ring
  have hg:Summable (fun n:ℕ=>(1/2:ℝ)^n*C) :=
    (summable_geometric_of_abs_lt_one (by norm_num:|(1/2:ℝ)|<1)).mul_right C
  have hab:Summable (fun n:ℕ=>|realTerm δ (n+301) x|) :=
    Summable.of_nonneg_of_le (fun _=>abs_nonneg _) htail hg
  have ht:=(trig_series δ hδ x).summable.sum_add_tsum_nat_add 301
  rw [(trig_series δ hδ x).tsum_eq] at ht
  have he:trigReal δ x-(∑ j∈Finset.range 301,realTerm δ j x)=
      ∑' j:ℕ,realTerm δ (j+301) x:=by linarith
  rw [he]
  calc
    _ ≤ ∑' j:ℕ, |realTerm δ (j+301) x| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f:=fun n:ℕ=>realTerm δ (n+301) x)
        (by simpa only [Real.norm_eq_abs] using hab)
    _ ≤ ∑' j:ℕ,(1/2:ℝ)^j*C := hab.tsum_le_tsum htail hg
    _ = 2*C:=by
      rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    _ ≤ 1/(Q:ℝ):=by
      dsimp [C]
      have hf:=tail_factorial_large δ hδ
      have hp:0<((602+δ).factorial:ℝ):=by positivity
      rw [show 2*((8:ℝ)^(602+δ)/((602+δ).factorial:ℝ))=
        2*(8:ℝ)^(602+δ)/((602+δ).factorial:ℝ) by ring,
        div_le_div_iff₀ hp Qr_pos]
      nlinarith [hf]
def nextTerm (δ k:ℕ) (u p:ℤ) : ℤ :=
  (-p*u^2)/(Q^2*termDen δ k)

theorem nextTerm_round (δ k:ℕ) (u p:ℤ) :
    |val (nextTerm δ k u p)-(-val p*(val u)^2/(termDen δ k:ℝ))|≤1/(Q:ℝ) := by
  have hd:0<Q^2*termDen δ k:=mul_pos (pow_pos Q_pos _) (termDen_pos _ _)
  have h:=val_ediv_error (-p*u^2) (Q^2*termDen δ k) hd
  have he: ((-p*u^2:ℤ):ℝ)/((Q^2*termDen δ k:ℤ):ℝ)/(Q:ℝ)=
      -val p*(val u)^2/(termDen δ k:ℝ):=by
    unfold val
    push_cast
    field_simp [Qr_pos.ne',(termDen_rpos δ k).ne'] <;> ring
  rw [he] at h
  exact h


/-- Backward one-accumulator Horner evaluation. Unlike a nested
double-angle computation, each recursion uses its single previous
integer exactly once. -/
def realHorner (δ:ℕ) (x:ℝ) : ℕ→ℕ→ℝ
  | 0,_=>1
  | l+1,k=>1-x^2/(termDen δ k:ℝ)*realHorner δ x l (k+1)

def intHorner (δ:ℕ) (u:ℤ) : ℕ→ℕ→ℤ
  | 0,_=>Q
  | l+1,k=>Q+nextTerm δ k u (intHorner δ u l (k+1))

theorem realHorner_factor (δ:ℕ) (x:ℝ) (l k:ℕ) :
    realTerm δ k x*realHorner δ x l k=
      ∑ j∈Finset.range (l+1),realTerm δ (k+j) x := by
  induction l generalizing k with
  | zero=>simp [realHorner]
  | succ l ih=>
    rw [realHorner,Finset.sum_range_succ']
    have he: (∑ j∈Finset.range (l+1),realTerm δ (k+(j+1)) x)=
        ∑ j∈Finset.range (l+1),realTerm δ (k+1+j) x := by
      apply Finset.sum_congr rfl
      intro j hj
      congr 1
      omega
    rw [he,←ih (k+1),realTerm_succ δ k x]
    simp only [Nat.add_zero]
    ring

def Hbudget (k:ℕ) : ℝ := 2*(65:ℝ)^(6-k)/(Q:ℝ)
theorem Hbudget_lower (k:ℕ) : 2/(Q:ℝ)≤Hbudget k := by
  unfold Hbudget
  apply div_le_div_of_nonneg_right _ Qr_pos.le
  have h:1≤(65:ℝ)^(6-k):=one_le_pow₀ (by norm_num)
  linarith
theorem Hbudget_nonneg (k:ℕ) : 0≤Hbudget k :=
  (div_nonneg (by norm_num : (0:ℝ)≤2) Qr_pos.le).trans (Hbudget_lower k)
theorem Hbudget_late (k:ℕ) (hk:6≤k) : Hbudget k=2/(Q:ℝ) := by
  unfold Hbudget
  rw [Nat.sub_eq_zero_of_le hk,pow_zero,mul_one]
theorem Hbudget_early (k:ℕ) (hk:k<6) : Hbudget k=65*Hbudget (k+1) := by
  unfold Hbudget
  rw [show 6-k=(6-(k+1))+1 by omega,pow_succ]
  ring

theorem Hbudget_recur (δ k:ℕ) (x:ℝ) (hx:|x|≤8) :
    1/(Q:ℝ)+(x^2/(termDen δ k:ℝ))*Hbudget (k+1)≤Hbudget k := by
  by_cases hk:6≤k
  · rw [Hbudget_late k hk,Hbudget_late (k+1) (by omega)]
    calc
      _ ≤ 1/(Q:ℝ)+(1/2:ℝ)*(2/(Q:ℝ)):=add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (multiplier_half_late δ k hk x hx) (div_nonneg (by norm_num) Qr_pos.le))
      _ = _:=by ring
  · have hm: x^2/(termDen δ k:ℝ)≤32 :=(multiplier_large δ k x hx).2
    rw [Hbudget_early k (by omega)]
    calc
      _ ≤ 1/(Q:ℝ)+32*Hbudget (k+1):=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hm (Hbudget_nonneg _))
      _ ≤ _:=by
        have hh:1/(Q:ℝ)≤Hbudget (k+1):=(div_le_div_of_nonneg_right (by norm_num:(1:ℝ)≤2) Qr_pos.le).trans (Hbudget_lower _)
        linarith only [hh,Hbudget_nonneg (k+1)]

theorem horner_error_large (δ:ℕ) (u:ℤ) (hu:|val u|≤8) (l k:ℕ) :
    |val (intHorner δ u l k)-realHorner δ (val u) l k|≤Hbudget k := by
  induction l generalizing k with
  | zero=>simpa [intHorner,realHorner] using Hbudget_nonneg k
  | succ l ih=>
    let p:=intHorner δ u l (k+1)
    let H:=realHorner δ (val u) l (k+1)
    let m:ℝ:=(val u)^2/(termDen δ k:ℝ)
    have hm0:0≤m:=(multiplier_large δ k (val u) hu).1
    have he:|val p-H|≤Hbudget (k+1):=ih (k+1)
    have hround:=nextTerm_round δ k u p
    have hround':|val (nextTerm δ k u p)-(-m*val p)|≤1/(Q:ℝ):=by
      convert hround using 1
      dsimp [m];ring
    have hmul:|(-m*val p)-(-m*H)|≤m*Hbudget (k+1):=by
      rw [show -m*val p- -m*H= -m*(val p-H) by ring,abs_mul,abs_neg,abs_of_nonneg hm0]
      exact mul_le_mul_of_nonneg_left he hm0
    change |val (Q+nextTerm δ k u p)-(1-m*H)|≤_
    rw [val_add,val_Q,show 1+val (nextTerm δ k u p)-(1-m*H)=
      val (nextTerm δ k u p)-(-m*H) by ring]
    calc
      _ ≤ |val (nextTerm δ k u p)-(-m*val p)| +|(-m*val p)-(-m*H)|:=
        abs_sub_le _ _ _
      _ ≤ 1/(Q:ℝ)+m*Hbudget (k+1):=add_le_add hround' hmul
      _ ≤ _:=Hbudget_recur δ k (val u) hu

def taylorInt (δ:ℕ) (u:ℤ) : ℤ :=
  if δ=0 then intHorner δ u 300 0 else (u*intHorner δ u 300 0)/Q

theorem taylorHorner_large (δ:ℕ) (hδ:δ≤1) (u:ℤ) (hu:|val u|≤8) :
    |val (taylorInt δ u)-trigReal δ (val u)|≤(10^13:ℝ)/(Q:ℝ) := by
  have hbase:|val (intHorner δ u 300 0)-realHorner δ (val u) 300 0|≤Hbudget 0:=
    horner_error_large δ u hu 300 0
  have hfactor:=realHorner_factor δ (val u) 300 0
  simp only [Nat.zero_add] at hfactor
  have htail:=taylor_tail_large δ hδ (val u) hu
  have hpoly:|val (taylorInt δ u)-
        ∑ j∈Finset.range 301,realTerm δ j (val u)|≤8*Hbudget 0+1/(Q:ℝ):=by
    rw [←hfactor]
    interval_cases δ
    · have hz:realTerm 0 0 (val u)=1:=by simp [realTerm]
      rw [hz,taylorInt]
      simp only [ite_true,one_mul]
      exact hbase.trans (by linarith [Hbudget_nonneg 0,div_nonneg (by norm_num : (0:ℝ)≤1) Qr_pos.le])
    · have hround:=val_ediv_error (u*intHorner 1 u 300 0) Q Q_pos
      have he:((u*intHorner 1 u 300 0:ℤ):ℝ)/(Q:ℝ)/(Q:ℝ)=
          val u*val (intHorner 1 u 300 0):=by
        unfold val
        push_cast
        ring
      rw [he] at hround
      have hz:realTerm 1 0 (val u)=val u:=by simp [realTerm]
      rw [hz,taylorInt]
      simp only [one_ne_zero,ite_false]
      have hmul:|val u*val (intHorner 1 u 300 0)-
          val u*realHorner 1 (val u) 300 0|≤8*Hbudget 0:=by
        rw [←mul_sub,abs_mul]
        exact mul_le_mul hu hbase (abs_nonneg _) (by norm_num)
      calc
        _ ≤ |val ((u*intHorner 1 u 300 0)/Q)-val u*val (intHorner 1 u 300 0)| +
            |val u*val (intHorner 1 u 300 0)-val u*realHorner 1 (val u) 300 0|:=abs_sub_le _ _ _
        _ ≤ 1/(Q:ℝ)+8*Hbudget 0:=add_le_add hround hmul
        _ = _:=by ring
  have hfinal:8*Hbudget 0+2/(Q:ℝ)≤(10^13:ℝ)/(Q:ℝ):=by
    unfold Hbudget
    rw [show 8*(2*(65:ℝ)^(6-0)/(Q:ℝ))+2/(Q:ℝ)=
      (16*(65:ℝ)^6+2)/(Q:ℝ) by ring]
    apply div_le_div_of_nonneg_right _ Qr_pos.le
    norm_num
  calc
    _ ≤ |val (taylorInt δ u)-(∑ j∈Finset.range 301,realTerm δ j (val u))| +
        |(∑ j∈Finset.range 301,realTerm δ j (val u))-trigReal δ (val u)|:=abs_sub_le _ _ _
    _ ≤ (8*Hbudget 0+1/(Q:ℝ))+1/(Q:ℝ):=add_le_add hpoly (by rw [abs_sub_comm];exact htail)
    _ = 8*Hbudget 0+2/(Q:ℝ):=by ring
    _ ≤ _:=hfinal

#print axioms taylorHorner_large
end
end A38FPI
