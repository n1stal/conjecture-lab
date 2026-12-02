module
public import MomentLowerParams
public import MomentLowerDual
public import MomentSourceUpper

@[expose] public section
namespace WangMomentSharp
open Filter Topology Real Polynomial Polynomial.Chebyshev
noncomputable section
set_option maxHeartbeats 1000000

theorem lower_dual_eventually : ∀ᶠ n:ℕ in atTop,
    dualBound n (lowerD n) (lowerB n) (lowerH n) (lowerTau n/(2*(n:ℝ))) ≤ 1/2 := by
  have hL := (tendsto_atTop.1 lowerLog_atTop) 2
  have hs := (tendsto_order.1 (lowerLog_pow_div 2)).2 2 (by norm_num)
  have hlogn := (tendsto_order.1 (lowerLog_pow_div 1)).2 2 (by norm_num)
  have hevent := (tendsto_atTop.1 lowerLog_atTop) (48*Real.exp 3)
  have hnevent : ∀ᶠ n:ℕ in atTop, (96*Real.exp 5)≤(n:ℝ) :=
    (tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R:=ℝ))) _
  filter_upwards [lower_params_eventually,hL,hs,hlogn,hevent,hnevent,eventually_ge_atTop (2:ℕ)] with n hp hL hs hlogn hbig hnBig hn
  obtain ⟨_,ht,htL,_,hb,hb1,hH,hdle,hdgt,hHle,_⟩ := hp
  let L := lowerLog n
  let t := lowerTau n
  let d := lowerD n
  let H : ℝ := lowerH n
  let b := lowerB n
  let N : ℝ := n
  have hN : 0<N := by dsimp[N]; positivity
  have hN2 : 2≤N := by dsimp[N]; exact_mod_cast hn
  have hL0 : 0<L := by dsimp[L]; linarith
  have hH0 : 0<H := by dsimp[H]; exact_mod_cast (show 0<lowerH n by omega)
  have hdN : (d:ℝ)≤N := by
    dsimp[d,N,L] at *
    exact hdle.trans ((div_le_iff₀ hL0).2 (by nlinarith))
  have hdT : (d:ℝ)*t/N≤2 := by
    have h1:(d:ℝ)*L≤2*N:=(le_div_iff₀ hL0).1 hdle
    exact (div_le_iff₀ hN).2 ((mul_le_mul_of_nonneg_left htL (by positivity : 0≤(d:ℝ))).trans h1)
  have htN : t/(2*N)≤1 := by
    apply (div_le_iff₀ (by positivity : 0<2*N)).2
    have hh: L/N<2 := by simpa [pow_one,L,N] using hlogn
    linarith [(div_lt_iff₀ hN).1 hh]
  have harg : (((2*(n+d):ℕ):ℝ)+1)*(t/(2*N))≤t+3 := by
    push_cast
    have he:(2*(N+(d:ℝ))+1)*(t/(2*N))=t+(d:ℝ)*t/N+t/(2*N):=by field_simp
    change (2*(N+(d:ℝ))+1)*(t/(2*N))≤t+3
    rw [he]
    linarith
  have hExp : Real.exp ((((2*(n+d):ℕ):ℝ)+1)*(t/(2*N)))≤ Real.exp 3 * (2*N/L^8) := by
    calc
      _ ≤ Real.exp (t+3) := Real.exp_le_exp.mpr harg
      _ = _ := by
        dsimp [t,lowerTau]
        change Real.exp (L-8*Real.log L+3)=_
        rw [Real.exp_add, Real.exp_sub, show (8:ℝ)=((8:ℕ):ℝ) by norm_num, Real.exp_nat_mul]
        have hEL : Real.exp L=2*N := Real.exp_log (by positivity)
        rw [hEL, Real.exp_log hL0]
        ring
  have hLog : 1+Real.log (((2*(n+d):ℕ):ℝ)+1)≤3*L := by
    have hw : 0<((2*(n+d):ℕ):ℝ)+1 := by positivity
    have hh : ((2*(n+d):ℕ):ℝ)+1≤(2*N)^2 := by
      push_cast
      change 2*(N+(d:ℝ))+1≤(2*N)^2
      nlinarith
    have hh' := Real.log_le_log hw hh
    rw [Real.log_pow] at hh'
    change Real.log (((2*(n+d):ℕ):ℝ)+1)≤2*L at hh'
    linarith
  have hInvH : 1/H≤L^4/(2*N) := by
    apply (div_le_div_iff₀ hH0 (by positivity : 0<2*N)).2
    have hh:2*N≤H*L^4 := (div_le_iff₀ (by positivity : 0<L^4)).1 hHle
    linarith
  let s := L^2/(2*N)
  have hs0 : 0<s := by dsimp[s]; positivity
  have hs1 : s≤1 := by
    have he:L^2/N<2 := hs
    apply (div_le_iff₀ (by positivity : 0<2*N)).2
    linarith [(div_lt_iff₀ hN).1 he]
  have hbEq : b=1-s^2 := by dsimp[b,lowerB,s,L,N]; field_simp; ring
  have hcos : Real.cosh s≤1/b := by
    have h1 := one_sub_inv_cosh s hs0.le
    have h2 : b≤(Real.cosh s)⁻¹ := by rw [hbEq]; nlinarith
    apply (le_div_iff₀ hb).2
    have hh := mul_le_mul_of_nonneg_left h2 (Real.cosh_pos s).le
    rw [mul_inv_cancel₀ (Real.cosh_pos s).ne'] at hh
    exact hh
  have hds : L-1≤(d:ℝ)*s := by
    have hh : 2*N < ((d:ℝ)+1)*L := (div_lt_iff₀ hL0).1 hdgt
    have hss : 2*N*s = L^2 := by dsimp[s];field_simp
    have hh' := mul_le_mul_of_nonneg_right hh.le (show 0≤s by positivity)
    have hh'' : L≤((d:ℝ)+1)*s := by
      apply (le_of_mul_le_mul_right _ hL0)
      nlinarith only [hh',hss]
    linarith
  have hT : N / Real.exp 1 ≤ |(T ℝ d).eval (1/b)| := by
    have hmono := T_abs_mono d (Real.cosh s) (1/b) (Real.one_le_cosh _) hcos
    rw [T_real_cosh,abs_of_pos (Real.cosh_pos _)] at hmono
    have h1 : Real.exp (L-1)/2≤Real.cosh ((d:ℝ)*s):=by
      rw [Real.cosh_eq]
      have he:=Real.exp_le_exp.mpr hds
      linarith [Real.exp_pos (-((d:ℝ)*s))]
    have hEL : Real.exp L=2*N := Real.exp_log (by positivity)
    rw [Real.exp_sub,hEL] at h1
    push_cast at hmono
    exact (show N/Real.exp 1≤Real.cosh ((d:ℝ)*s) by convert h1 using 1 ; ring).trans hmono
  have hInvT : 1/((T ℝ d).eval (1/b))^2≤Real.exp 2/N^2 := by
    rw [←sq_abs]
    have h1 : 0< N/Real.exp 1 := by positivity
    have h2 : 0 < |(T ℝ d).eval (1/b)| := h1.trans_le hT
    have hh := (one_div_le_one_div_of_le (sq_pos_of_pos h1) (show (N/Real.exp 1)^2 ≤ |(T ℝ d).eval (1/b)|^2 by gcongr))
    apply hh.trans_eq
    rw [show Real.exp 2=Real.exp 1*Real.exp 1 by rw [←Real.exp_add];norm_num]
    field_simp
  have hmax : max (1/H) (1/((T ℝ d).eval (1/b))^2)≤L^4/(2*N)+Real.exp 2/N^2 :=
    max_le (hInvH.trans (le_add_of_nonneg_right (by positivity))) (hInvT.trans (le_add_of_nonneg_left (by positivity)))
  have hP : 0≤4/Real.pi*(1+Real.log (((2*(n+d):ℕ):ℝ)+1)) := by
    have hh : 1≤((2*(n+d):ℕ):ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) (2*(n+d))]
    exact mul_nonneg (by positivity) (by linarith [Real.log_nonneg hh])
  have hPbound : 4/Real.pi*(1+Real.log (((2*(n+d):ℕ):ℝ)+1))≤12*L := by
    have hpi:1≤Real.pi := by linarith [Real.one_le_pi_div_two]
    have ht0 : 0≤1+Real.log (((2*(n+d):ℕ):ℝ)+1) := by
      have hh : 1≤((2*(n+d):ℕ):ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) (2*(n+d))]
      linarith [Real.log_nonneg hh]
    calc
      _ ≤ 4*(1+Real.log (((2*(n+d):ℕ):ℝ)+1)) := by gcongr; exact (div_le_iff₀ Real.pi_pos).2 (by linarith)
      _ ≤ _ := by linarith
  have hX : 0≤max (1/H) (1/((T ℝ d).eval (1/b))^2) := by positivity
  unfold dualBound
  simp only [Nat.cast_add (m:=2*(n+lowerD n)) (n:=1), Nat.cast_one]
  change 4/Real.pi*(1+Real.log (((2*(n+d):ℕ):ℝ)+1))*Real.exp ((((2*(n+d):ℕ):ℝ)+1)*(t/(2*N)))*
    max (1/H) (1/((T ℝ d).eval (1/b))^2)≤1/2
  calc
    _ ≤ (12*L)*(Real.exp 3*(2*N/L^8))*(L^4/(2*N)+Real.exp 2/N^2) := by gcongr
    _ = 12*Real.exp 3/L^3+24*Real.exp 5/(N*L^7) := by rw [show Real.exp 5=Real.exp 3*Real.exp 2 by rw [←Real.exp_add];norm_num];field_simp;ring
    _ ≤ 1/2 := by
      have hLc : 48*Real.exp 3≤ L^3 := by
        have hh : L≤L^3 := by nlinarith [sq_nonneg (L-1),mul_nonneg (show 0≤L-1 by linarith) (show 0≤L^2 by positivity)]
        exact hbig.trans hh
      have hL7:1≤L^7 := one_le_pow₀ (by linarith)
      have hNlarge : 96*Real.exp 5 ≤ N*L^7:= hnBig.trans (by nlinarith)
      have hA:12*Real.exp 3/L^3≤1/4 := (div_le_iff₀ (by positivity)).2 (by linarith)
      have hB:24*Real.exp 5/(N*L^7)≤1/4 := (div_le_iff₀ (by positivity)).2 (by linarith)
      linarith

#print axioms lower_dual_eventually
end
end WangMomentSharp
