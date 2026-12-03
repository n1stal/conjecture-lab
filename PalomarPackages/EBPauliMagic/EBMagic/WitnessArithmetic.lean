module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Lean.Elab.Tactic.Omega

@[expose] public section


namespace EBMagic
set_option maxRecDepth 10000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
noncomputable def t:ℝ:=Real.sqrt 2/16
noncomputable def c:ℝ:=3*Real.sqrt 2/4
lemma t_pos:0<t:=by unfold t;positivity
lemma c_pos:0<c:=by unfold c;positivity
lemma sqrt_two_sq:Real.sqrt (2:ℝ)*Real.sqrt 2=2:=Real.mul_self_sqrt (by norm_num)
lemma t_sq:t*t=1/128:=by
  unfold t
  calc
    _=(Real.sqrt 2*Real.sqrt 2)/256:=by ring
    _=_:=by rw[sqrt_two_sq];norm_num
lemma c_sq:(2*c)*(2*c)=9/2:=by
  unfold c
  calc
    _=9*(Real.sqrt 2*Real.sqrt 2)/4:=by ring
    _=_:=by rw[sqrt_two_sq];norm_num
lemma twoct:2*c*t=3/16:=by
  unfold c t
  calc
    _=3*(Real.sqrt 2*Real.sqrt 2)/32:=by ring
    _=_:=by rw[sqrt_two_sq];norm_num
lemma even_squares {m n k:ℤ} (h:m*m+n*n=4*k): m%2=0 ∧ n%2=0 := by
  have hm:m=2*(m/2)+m%2:=by omega
  have hn:n=2*(n/2)+n%2:=by omega
  have mr:m%2=0∨m%2=1:=by omega
  have nr:n%2=0∨n%2=1:=by omega
  rcases mr with mr|mr <;> rcases nr with nr|nr
  · exact ⟨mr,nr⟩
  all_goals
    exfalso
    let a:=m/2;let b:=n/2
    have hma:m=2*a+m%2:=hm
    have hnb:n=2*b+n%2:=hn
    rw[mr] at hma;rw[nr] at hnb
    rw[hma,hnb] at h
    ring_nf at h
    omega
lemma gaussian_odd_norm (k:ℕ)(m n:ℤ)(h:m*m+n*n=2*(4:ℤ)^k):m*m=n*n:=by
  induction k generalizing m n with
  | zero =>
    norm_num at h
    have hm0:-1≤m:=by by_contra! hh; nlinarith [Int.le_sub_one_of_lt hh, sq_nonneg n]
    have hm1:m≤1:=by by_contra! hh; nlinarith [Int.add_one_le_of_lt hh,sq_nonneg n]
    have hn0:-1≤n:=by by_contra! hh; nlinarith [Int.le_sub_one_of_lt hh,sq_nonneg m]
    have hn1:n≤1:=by by_contra! hh; nlinarith [Int.add_one_le_of_lt hh,sq_nonneg m]
    have mm:m=-1∨m=0∨m=1:=by omega
    have nn:n=-1∨n=0∨n=1:=by omega
    rcases mm with rfl|rfl|rfl <;> rcases nn with rfl|rfl|rfl <;> norm_num at *
  | succ k ih =>
    have h4:m*m+n*n=4*(2*(4:ℤ)^k):=by rw[h,pow_succ];ring
    obtain ⟨hm,hn⟩:=even_squares h4
    let a:=m/2;let b:=n/2
    have ha:m=2*a:=by omega
    have hb:n=2*b:=by omega
    have hab:a*a+b*b=2*(4:ℤ)^k:=by rw[ha,hb] at h4;nlinarith
    have he:=ih a b hab
    rw[ha,hb];nlinarith
lemma dyadic_nonneg (a:ℝ)(h:a=0∨∃r:ℕ,a=2^r/128):0≤a:=by
  rcases h with h|⟨r,hr⟩
  · rw[h]
  · rw[hr];positivity
lemma dyadic_separation {r s:ℕ}(hrs:r<s):2*((2:ℝ)^r/128)≤(2:ℝ)^s/128:=by
  have h:=pow_le_pow_right₀ (a:=(2:ℝ)) (by norm_num) (show r+1≤s by omega)
  rw[pow_succ] at h
  linarith
lemma witness_arithmetic (a b x y:ℝ)
    (ha:a=0∨∃r:ℕ,a=2^r/128) (hb:b=0∨∃r:ℕ,b=2^r/128)
    (hg:x*x+y*y=a*b) (hi:∃m n:ℤ,x=(t/128)*m ∧ y=(t/128)*n):
    0≤a+b-2*c*x:=by
  have ha0:=dyadic_nonneg a ha
  have hb0:=dyadic_nonneg b hb
  have hcx:(2*c*x)^2=(9/2)*x*x:=by
    calc
      _=((2*c)*(2*c))*x*x:=by ring
      _=_:=by rw[c_sq]
  have hright:0≤a+b:=add_nonneg ha0 hb0
  have finish (h:(2*c*x)^2≤(a+b)^2):0≤a+b-2*c*x:=sub_nonneg.mpr (le_of_sq_le_sq h hright)
  rcases ha with ha|⟨r,hr⟩
  · have hx:x=0:=by rw[ha,zero_mul] at hg;nlinarith[sq_nonneg x,sq_nonneg y]
    rw[hx,mul_zero,sub_zero];exact hright
  rcases hb with hb|⟨s,hs⟩
  · have hx:x=0:=by rw[hb,mul_zero] at hg;nlinarith[sq_nonneg x,sq_nonneg y]
    rw[hx,mul_zero,sub_zero];exact hright
  by_cases hrs:r=s
  · subst s
    have hab:a=b:=hr.trans hs.symm
    obtain ⟨m,n,hm,hn⟩:=hi
    have hd:(t/128)^2=(1:ℝ)/2097152:=by rw[div_pow,pow_two,t_sq];norm_num
    have hcast:(t/128)^2*((m:ℝ)*(m:ℝ)+(n:ℝ)*(n:ℝ))=a*b:=by
      calc
        _=x*x+y*y:=by rw[hm,hn];ring
        _=_:=hg
    rw[hd,←hab,hr] at hcast
    have hp:(2:ℝ)*(4:ℝ)^(3+r)=128*(2:ℝ)^r*(2:ℝ)^r:=by
      have hp4:(4:ℝ)^r=(2:ℝ)^r*(2:ℝ)^r:=by rw[←mul_pow];norm_num
      rw[pow_add,hp4]
      norm_num <;> ring
    have hnR:(m:ℝ)*(m:ℝ)+(n:ℝ)*(n:ℝ)=2*(4:ℝ)^(3+r):=by
      rw[hp]
      nlinarith only[hcast]
    have hnZ:m*m+n*n=2*(4:ℤ)^(3+r):=by exact_mod_cast hnR
    have he:=gaussian_odd_norm (3+r) m n hnZ
    have heR:(m:ℝ)*(m:ℝ)=(n:ℝ)*(n:ℝ):=by exact_mod_cast he
    have hxy:x*x=y*y:=by
      calc
        _=(t/128)^2*((m:ℝ)*(m:ℝ)):=by rw[hm];ring
        _=(t/128)^2*((n:ℝ)*(n:ℝ)):=by rw[heR]
        _=_:=by rw[hn];ring
    apply finish
    rw[hcx,←hab] at *
    nlinarith [sq_nonneg a]
  · have sep:2*a≤b∨2*b≤a:=by
      rcases lt_or_gt_of_ne hrs with h|h
      · left;rw[hr,hs];exact dyadic_separation h
      · right;rw[hr,hs];exact dyadic_separation h
    have bound:(9/2)*a*b≤(a+b)^2:=by
      rcases sep with h|h
      · have hh:=mul_nonneg (sub_nonneg.mpr h) (show 0≤2*b-a by linarith)
        nlinarith only[hh]
      · have hh:=mul_nonneg (sub_nonneg.mpr h) (show 0≤2*a-b by linarith)
        nlinarith only[hh]
    apply finish
    rw[hcx]
    have hx:x*x≤a*b:=by nlinarith[sq_nonneg y]
    nlinarith only[bound,hx]
#print axioms witness_arithmetic
end EBMagic
