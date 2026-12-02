module
public import Scalar
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
namespace RandomIndependent
open Finset Filter
open scoped Topology
noncomputable section

def qBound (r:ℕ):ℝ:=49*(r:ℝ)^2/(2:ℝ)^r

def badBound (r:ℕ):ℝ:=200*(7*(r:ℝ)+1)*(qBound r)^2+1/(2:ℝ)^r

theorem choose_two_mul (k:ℕ):2*k.choose 2=k*(k-1):=by
  induction k with
  | zero=>decide
  | succ k ih=>
    rw[choose_two_succ]
    by_cases hk:k=0
    · simp[hk]
    · have hPred:(k+1)-1=k:=by omega
      rw[hPred]
      have hEq:k-1+1=k:=by omega
      have hProd:k*(k-1)+k=k*k:=by
        calc
          _ = k*((k-1)+1) := by rw[Nat.mul_add,Nat.mul_one]
          _ = _ := by rw[hEq]
      nlinarith only [ih,hProd]

theorem seven_r_le_exp (r:ℕ)(hr:1≤r):7*r≤2^(5*r):=by
  induction r with
  | zero=>omega
  | succ r ih=>
    by_cases hr':1≤r
    · have h:=ih hr'
      rw[show 5*r.succ=5*r+5 by omega,pow_add]
      norm_num
      nlinarith
    · have hr0:r=0:=by omega
      subst r
      decide

theorem threshold_K_le (n r:ℕ)(hr:50≤r)(hn:2^(5*r)≤n):7*r≤n:=
  (seven_r_le_exp r (by omega)).trans hn

theorem threshold_term (n r k j:ℕ)(hr:50≤r)(hn:2^(5*r)≤n)
    (hk:k≤7*r)(hj:j≤k)(_h2:2≤j):
    (2:ℝ)^(j.choose 2)*(((k:ℝ)^2/(n:ℝ))^j)≤(qBound r)^j:=by
  have hchoose:=choose_two_mul j
  have hJL:(j:ℤ)≤7*r:=by omega
  have hJ':j-1≤8*r:=by omega
  have hp:=Nat.mul_le_mul_left j hJ'
  have hExp:j.choose 2≤4*r*j:=by nlinarith only [hchoose,hp]
  have hN:0<(n:ℝ):=by exact_mod_cast ((Nat.pow_pos (by decide : 0<2) : 0<2^(5*r)).trans_le hn)
  have hpow:(2:ℝ)^(j.choose 2)≤((2:ℝ)^(4*r))^j:=by
    rw[←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hExp
  have hK:(k:ℝ)≤7*r:=by exact_mod_cast hk
  have hKsq:(k:ℝ)^2≤49*(r:ℝ)^2:=by
    have hp:=mul_nonneg (show 0≤7*(r:ℝ)-(k:ℝ) by linarith) (show 0≤7*(r:ℝ)+(k:ℝ) by positivity)
    nlinarith
  have hnR:(2:ℝ)^(5*r)≤n:=by exact_mod_cast hn
  have hA: (2:ℝ)^(4*r)*((k:ℝ)^2/(n:ℝ))≤qBound r:=by
    unfold qBound
    have hPos:0<(2:ℝ)^r:=by positivity
    rw[←mul_div_assoc]
    apply (div_le_div_iff₀ hN hPos).2
    rw[mul_assoc, mul_comm ((k:ℝ)^2) ((2:ℝ)^r),←mul_assoc,←pow_add]
    rw[show 4*r+r=5*r by omega]
    calc
      _ ≤ (2:ℝ)^(5*r)*(49*(r:ℝ)^2):=mul_le_mul_of_nonneg_left hKsq (by positivity)
      _ ≤ _ :=by rw[mul_comm ((2:ℝ)^(5*r))];exact mul_le_mul_of_nonneg_left hnR (by positivity)
  calc
    _ ≤ ((2:ℝ)^(4*r))^j*(((k:ℝ)^2/(n:ℝ))^j):=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = ((2:ℝ)^(4*r)*((k:ℝ)^2/(n:ℝ)))^j:=by rw[mul_pow]
    _ ≤ _ :=pow_le_pow_left₀ (by positivity) hA _

theorem threshold_parameters (n r:ℕ)(hr:50≤r)(hn:2^(5*r)≤n):
    7*r≤n ∧ ∀k≤7*r,∀j≤k,2≤j→
      (2:ℝ)^(j.choose 2)*(((k:ℝ)^2/(n:ℝ))^j)≤(qBound r)^j :=
  ⟨threshold_K_le n r hr hn,fun k hk j hj h2=>threshold_term n r k j hr hn hk hj h2⟩

theorem geometric_tail (q:ℝ)(hq:0≤q)(hhalf:q≤1/2)(k:ℕ):
    ∑j∈Icc 2 k,q^j≤2*q^2:=by
  by_cases hk:k=0
  · subst k; simp [sq_nonneg]
  · have H:∀k:ℕ,1≤k→∑j∈Icc 2 k,q^j≤2*q^2-2*q^(k+1):=by
      intro k
      induction k with
      | zero=>omega
      | succ k ih=>
        intro hk'
        by_cases hk0:k=0
        · subst k
          have he:Icc 2 1=∅:=by ext j;simp
          rw[he,sum_empty]
          norm_num
        · have hI:Icc 2 (k+1)=insert (k+1) (Icc 2 k):=by ext j;simp;omega
          rw[hI,sum_insert (by simp)]
          have hp:=pow_nonneg hq (k+1)
          have hOld:=ih (by omega)
          have hpEq:q^(k+1+1)=q^(k+1)*q:=pow_succ _ _
          rw[hpEq]
          have hmul:=mul_nonneg hp (show 0≤1-2*q by linarith)
          linarith only [hOld,hmul]
    have hOld:=H k (by omega)
    have hp:=pow_nonneg hq (k+1)
    linarith

theorem tail_exponent (r:ℕ)(hr:50≤r):
    (5*r+5)*(2*(7*r)+1)+r≤(7*r).choose 2+(7*r)*(7*r+1):=by
  have h:=choose_two_mul (7*r)
  have hEq:7*r-1+1=7*r:=by omega
  have hPoly:(7*r)*(7*r-1)+(7*r)=(7*r)*(7*r):=by
    calc
      _ = (7*r)*((7*r-1)+1):=by rw[Nat.mul_add,Nat.mul_one]
      _ = _ :=by rw[hEq]
  have hR:0≤((r:ℤ)-50)*(r:ℤ):=mul_nonneg (by omega) (by omega)
  have hR':0≤(r:ℤ)-50:=by omega
  have hh:2*(7*r).choose 2+(7*r)=(7*r)*(7*r):=by omega
  have hCast:(2:ℤ)*((7*r).choose 2)+7*(r:ℤ)=(7*(r:ℤ))*(7*(r:ℤ)):=by exact_mod_cast hh
  zify
  nlinarith only [hCast,hR,hR']

theorem tail_scalar (n r:ℕ)(hr:50≤r)(hn:n<2^(5*r+5)):
    (n:ℝ)^(2*(7*r)+1)/(2:ℝ)^((7*r).choose 2+(7*r)*(7*r+1))≤1/(2:ℝ)^r:=by
  have hN:(n:ℝ)≤(2:ℝ)^(5*r+5):=by exact_mod_cast hn.le
  have hp: (n:ℝ)^(2*(7*r)+1)≤((2:ℝ)^(5*r+5))^(2*(7*r)+1):=
    pow_le_pow_left₀ (by positivity) hN _
  rw[←pow_mul] at hp
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw[one_mul]
  calc
    _ ≤ (2:ℝ)^((5*r+5)*(2*(7*r)+1))*(2:ℝ)^r :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = (2:ℝ)^((5*r+5)*(2*(7*r)+1)+r) := by rw[pow_add]
    _ ≤ _ :=pow_le_pow_right₀ (by norm_num) (tail_exponent r hr)

theorem scale_exists (R n:ℕ)(hn:2^(5*R)≤n):
    ∃r:ℕ,R≤r∧2^(5*r)≤n∧n<2^(5*r+5):=by
  let r:=Nat.log 32 n
  have hN:n≠0:=by have hp:0<2^(5*R):=Nat.pow_pos (by decide);omega
  have hpow(t:ℕ):32^t=2^(5*t):=by rw[pow_mul];norm_num
  have h₁:32^r≤n:=Nat.pow_log_le_self 32 hN
  have h₂:n<32^(r+1):=Nat.lt_pow_succ_log_self (by decide) n
  have hR:R≤r:=Nat.le_log_of_pow_le (by decide) (by rw[hpow];exact hn)
  refine ⟨r,hR,by rw[←hpow];exact h₁,?_⟩
  rw[hpow,show 5*(r+1)=5*r+5 by omega] at h₂
  exact h₂

theorem qBound_nonneg (r:ℕ):0≤qBound r:=by unfold qBound;positivity

theorem qBound_tendsto : Tendsto qBound atTop (𝓝 0):=by
  have h:=tendsto_pow_const_div_const_pow_of_one_lt 2 (r:=2) (by norm_num)
  have hc:Tendsto (fun _ : ℕ=>(49:ℝ)) atTop (𝓝 49):=tendsto_const_nhds
  have hmul:=hc.mul h
  unfold qBound
  simpa only [mul_zero,←mul_div_assoc] using hmul

theorem badBound_tendsto : Tendsto badBound atTop (𝓝 0):=by
  have h5:=tendsto_pow_const_div_const_pow_of_one_lt 5 (r:=4) (by norm_num)
  have h4:=tendsto_pow_const_div_const_pow_of_one_lt 4 (r:=4) (by norm_num)
  have h0:=tendsto_pow_const_div_const_pow_of_one_lt 0 (r:=2) (by norm_num)
  have h5':Tendsto (fun r:ℕ=>(200*7*49^2:ℝ)*((r:ℝ)^5/(4:ℝ)^r)) atTop (𝓝 0):=by
    have hc:Tendsto (fun _ : ℕ=>(200*7*49^2:ℝ)) atTop (𝓝 (200*7*49^2:ℝ)):=tendsto_const_nhds
    simpa using hc.mul h5
  have h4':Tendsto (fun r:ℕ=>(200*49^2:ℝ)*((r:ℝ)^4/(4:ℝ)^r)) atTop (𝓝 0):=by
    have hc:Tendsto (fun _ : ℕ=>(200*49^2:ℝ)) atTop (𝓝 (200*49^2:ℝ)):=tendsto_const_nhds
    simpa using hc.mul h4
  have h0':Tendsto (fun r:ℕ=>1/(2:ℝ)^r) atTop (𝓝 0):=by simpa using h0
  have ht: Tendsto (fun r:ℕ=>(200*7*49^2:ℝ)*((r:ℝ)^5/(4:ℝ)^r)+
      (200*49^2:ℝ)*((r:ℝ)^4/(4:ℝ)^r)+1/(2:ℝ)^r) atTop (𝓝 0):=by
    simpa using (h5'.add h4').add h0'
  convert ht using 1
  funext r
  unfold badBound qBound
  have hp:(4:ℝ)^r=((2:ℝ)^r)^2:=by rw[show (4:ℝ)=2^2 by norm_num,←pow_mul,←pow_mul,Nat.mul_comm]
  rw[hp]
  field_simp

theorem qBound_eventually_half : ∀ᶠr:ℕ in atTop,qBound r≤1/2:=
  qBound_tendsto.eventually_le_const (by norm_num)

#print axioms tail_scalar
#print axioms badBound_tendsto
end
end RandomIndependent
