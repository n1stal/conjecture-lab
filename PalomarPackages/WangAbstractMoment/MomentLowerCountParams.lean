module
public import MomentLowerCountGeneral
public import MomentLowerParams
public import MomentSourceUpper
@[expose] public section
open Filter Topology Polynomial Finset Set Real MeasureTheory
namespace WangMomentSharp
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

def lowerC (n:ℕ):ℝ:=Real.sqrt ((lowerA n)^2-4*((lowerA n)^2-(lowerB n)^2))

/-- For the source's logarithmic parameter schedule, an explicit (loose)
cluster-size bound is enough for a sharp leading asymptotic constant. -/
theorem lower_count_params_eventually : ∀ᶠ n:ℕ in atTop,
    0<lowerC n ∧ lowerC n≤lowerB n ∧
    (lowerC n)^2=(lowerA n)^2-4*((lowerA n)^2-(lowerB n)^2) ∧
    2*(lowerH n:ℝ)*lowerRootFactor n (lowerA n) (lowerC n)≤Real.exp (39*(lowerLog n)^2):=by
  have hsmall := (tendsto_order.1 (lowerLog_pow_div 2)).2 (1/4:ℝ) (by norm_num)
  have hA2 := (tendsto_order.1 lowerA_tendsto).2 2 (by norm_num)
  filter_upwards [lower_params_eventually,hsmall,hA2,eventually_ge_atTop (1:ℕ)] with n h hsmall hA2 hn
  obtain ⟨hL,hτ,hτL,ha,hb,hb1,hH,hD1,hD2,hH1,hH2⟩:=h
  let N:ℝ:=n
  let L:=lowerLog n
  let a:=lowerA n
  let b:=lowerB n
  let c:=lowerC n
  let H:ℝ:=lowerH n
  let s:=L^2/N
  let θ:=lowerTau n/(2*N)
  let δ:=a^2-b^2
  have hN:1≤N:=by dsimp[N];exact_mod_cast hn
  have hN0:0<N:=by linarith
  have hL0:0<L:=by linarith
  have hs0:0<s:=by dsimp[s];positivity
  have hs1:s≤1/4:=hsmall.le
  have hH0:0<H:=by dsimp[H];exact_mod_cast (show 0<lowerH n by omega)
  have hθ0:0≤θ:=by dsimp[θ];positivity
  have hθs:θ≤s/2:=by
    dsimp[θ,s]
    have hLL:L≤L^2:=by nlinarith only [hL,mul_nonneg (show 0≤L by linarith) (show 0≤L-1 by linarith)]
    have he:L^2/N/2=L^2/(2*N):=by ring
    rw [he]
    exact div_le_div_of_nonneg_right (hτL.trans hLL) (by positivity)
  have hθsq:θ^2≤s^2/4:=by
    have hh:=pow_le_pow_left₀ hθ0 hθs 2
    nlinarith
  have hbEq:b=1-s^2/4:=by
    dsimp[b,lowerB,s,L,N]
    ring
  have haEq:a=Real.cosh θ:=rfl
  have haSub:a-1≤θ^2:=by
    have hh:=one_sub_inv_cosh θ hθ0
    rw [←haEq] at hh
    have hm:=mul_le_mul_of_nonneg_right hh (show 0≤a by linarith)
    have he:(1-a⁻¹)*a=a-1:=by field_simp [show a≠0 by linarith]
    rw [he] at hm
    have hA2':a≤2:=hA2.le
    nlinarith only [hm,mul_nonneg (show 0≤2-a by linarith) (sq_nonneg θ)]
  have hδ0:0<δ:=by
    dsimp[δ]
    nlinarith only [mul_pos (show 0<a-b by linarith) (show 0<a+b by linarith)]
  have hδs:δ≤2*s^2:=by
    have h1:(a-1)*(a+1)≤3*(a-1):=by nlinarith only [mul_nonneg (show 0≤a-1 by linarith) (show 0≤2-a by linarith)]
    have h2:(1-b)*(1+b)≤2*(1-b):=by nlinarith only [sq_nonneg (1-b)]
    have h3:(1-b)=s^2/4:=by linarith [hbEq]
    dsimp[δ]
    nlinarith only [h1,h2,h3,haSub,hθsq,sq_nonneg s]
  have hsSquare:s^2≤1/16:=by
    have h:=pow_le_pow_left₀ hs0.le hs1 2
    norm_num at h ⊢
    exact h
  have hcArg:1/2≤a^2-4*δ:=by nlinarith only [hδs,hsSquare,sq_nonneg (a-1),show 1<a by exact ha]
  have hcSquare:c^2=a^2-4*δ:=Real.sq_sqrt (by linarith)
  have hcNonneg:0≤c:=Real.sqrt_nonneg _
  have hcHalf:1/2≤c:=by
    by_contra Hbad
    have hbad:c<1/2:=lt_of_not_ge Hbad
    nlinarith only [hcSquare,hcArg,mul_pos (sub_pos.mpr hbad) (show 0<c+1/2 by linarith)]
  have hc0:0<c:=by linarith
  have hcb:c≤b:=by
    have hsq:c^2≤b^2:=by dsimp[δ] at *;linarith
    nlinarith only [hsq,show 0<b by exact hb,hcNonneg,mul_nonneg (show 0≤b+c by linarith) (sub_nonneg.mpr (show 0≤b+c by linarith))]
  have hcA:c≤a:=hcb.trans (hb1.trans ha).le
  have hac:a-c≤4*δ:=by
    have hmul: (a-c)*(a+c)=4*δ:=by nlinarith only [hcSquare]
    have h:=mul_nonneg (sub_nonneg.mpr hcA) (show 0≤a+c-1 by linarith)
    nlinarith only [hmul,h]
  have hratio:a/c-1≤8*δ:=by
    have hEq:a/c-1=(a-c)/c:=by field_simp
    rw [hEq,div_le_iff₀ hc0]
    nlinarith only [hac,mul_nonneg hδ0.le (show 0≤c-1/2 by linarith)]
  have hratio1:1≤a/c:=(le_div_iff₀ hc0).mpr (by simpa using hcA)
  let r:=Real.arcosh (a/c)
  have hr0:0≤r:=Real.arcosh_nonneg hratio1
  have hrCos:Real.cosh r=a/c:=Real.cosh_arcosh hratio1
  have hrS:r≤8*s:=by
    have hh:=cosh_minus_one_lower r hr0
    rw [hrCos] at hh
    have hsq:r^2≤32*s^2:=by linarith
    by_contra Hbad
    have hbad:8*s<r:=lt_of_not_ge Hbad
    nlinarith only [hsq,hs0,hr0,mul_pos (sub_pos.mpr hbad) (show 0<r+8*s by positivity),sq_nonneg s]
  have harg:((2*n+1:ℕ):ℝ)*r≤24*L^2:=by
    push_cast
    change (2*N+1)*r≤24*L^2
    have h1:=mul_le_mul_of_nonneg_left hrS (show 0≤2*N+1 by positivity)
    have h2:=mul_le_mul_of_nonneg_right (show 2*N+1≤3*N by linarith) (show 0≤8*s by positivity)
    have hsEq:N*s=L^2:=by dsimp[s];field_simp
    nlinarith only [h1,h2,hsEq]
  have hHexp:2*H≤Real.exp (3*L):=by
    have hH3:H≤3*N:=by
      have hLL:1≤L^4:=one_le_pow₀ hL
      have hh:2*N/L^4≤2*N:=(div_le_iff₀ (by positivity :0<L^4)).mpr (le_mul_of_one_le_right (by positivity) hLL)
      linarith [hH2]
    have hexp:Real.exp L=2*N:=Real.exp_log (by positivity)
    rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.exp_nat_mul,hexp]
    have hn2:1≤N^2:=one_le_pow₀ hN
    have hN3:6*N≤(2*N)^3:=by nlinarith only [mul_nonneg (show 0≤N by linarith) (show 0≤N^2-1 by linarith),hN]
    linarith
  have hLog:1+Real.log ((2*n+1:ℕ):ℝ)≤3*L:=by
    have hh:((2*n+1:ℕ):ℝ)≤(2*N)^2:=by
      push_cast
      change 2*N+1≤(2*N)^2
      nlinarith only [hN,mul_nonneg (show 0≤N-1 by linarith) (show 0≤N by linarith)]
    have h:=Real.log_le_log (by positivity :0<((2*n+1:ℕ):ℝ)) hh
    rw [Real.log_pow] at h
    change Real.log ((2*n+1:ℕ):ℝ)≤2*L at h
    linarith
  have hPref:4/π*(1+Real.log ((2*n+1:ℕ):ℝ))≤Real.exp (12*L^2):=by
    have hPi:1≤Real.pi:=by linarith [Real.one_le_pi_div_two]
    have hdiv:4/π≤4:=(div_le_iff₀ Real.pi_pos).mpr (by linarith)
    have hPos:0≤1+Real.log ((2*n+1:ℕ):ℝ):=by positivity
    have h:=mul_le_mul hdiv hLog hPos (by norm_num :0≤(4:ℝ))
    have hExp:=Real.add_one_le_exp (12*L^2)
    have hLL:L≤L^2:=by nlinarith only [mul_nonneg (show 0≤L by linarith) (show 0≤L-1 by linarith)]
    linarith
  have hPref0:0≤4/π*(1+Real.log ((2*n+1:ℕ):ℝ)):=by positivity
  have hF:lowerRootFactor n a c≤Real.exp (36*L^2):=by
    unfold lowerRootFactor
    have h:=mul_le_mul hPref (Real.exp_le_exp.mpr harg) (Real.exp_nonneg _) (Real.exp_nonneg _)
    change 4/π*(1+Real.log ((2*n+1:ℕ):ℝ))*Real.exp (((2*n+1:ℕ):ℝ)*r)≤_ at h
    rw [←Real.exp_add,show 12*L^2+24*L^2=36*L^2 by ring] at h
    exact h
  have hF0:0≤lowerRootFactor n a c:=by unfold lowerRootFactor;positivity
  have hFinal:=mul_le_mul hHexp hF hF0 (Real.exp_nonneg _)
  rw [←Real.exp_add] at hFinal
  refine ⟨hc0,hcb,hcSquare,hFinal.trans (Real.exp_le_exp.mpr ?_)⟩
  nlinarith only [mul_nonneg (show 0≤L by linarith) (show 0≤L-1 by linarith)]

/-- Explicit O(log² n) root count for every exact signed orthogonality set. -/
theorem lower_count_eventually : ∀ᶠ n:ℕ in atTop,∀S:Finset ℝ,
    (∀u∈S,0<u∧u<1)→S.card=n→
    (∀j<n,(∫ t in 0..1,(if lowerB n≤t then (lowerH n:ℝ) else 1)*tailSign ((jumpRootPoly S).eval (t^2))*t^(2*j))+
      ∫t in 1..lowerA n,t^(2*j)=0)→
    ((S.filter (lowerB n≤·)).card:ℝ)≤79*(lowerLog n)^2:=by
  filter_upwards [lower_params_eventually,lower_count_params_eventually] with n h hC S hS hSn horth
  obtain ⟨hL,_,_,ha,hb,hb1,hH,_,_,_,_⟩:=h
  obtain ⟨hc,hcb,hcEq,hbound⟩:=hC
  let T:=S.filter (lowerB n≤·)
  by_cases hT:T.Nonempty
  · have hh:=jump_root_count S (lowerA n) (lowerB n) (lowerC n) (lowerH n) n ha hb hb1 (by omega) hc hcb hcEq hS hSn horth hT
    have he:(3:ℝ)^(T.card-1)≤Real.exp (39*(lowerLog n)^2):=hh.trans hbound
    have hlog:=Real.log_le_log (by positivity :0<(3:ℝ)^(T.card-1)) he
    rw [Real.log_pow,Real.log_exp] at hlog
    have hlog3:1/2≤Real.log 3:=by linarith [Real.one_sub_inv_le_log_of_pos (by norm_num:0<(3:ℝ))]
    have hpos:1≤T.card:=card_pos.mpr hT
    rw [Nat.cast_sub hpos,Nat.cast_one] at hlog
    have hh:=mul_le_mul_of_nonneg_left hlog3 (show 0≤(T.card:ℝ)-1 by exact sub_nonneg.mpr (by exact_mod_cast hpos))
    change (T.card:ℝ)≤79*(lowerLog n)^2
    have hL2:1≤(lowerLog n)^2:=one_le_pow₀ hL
    nlinarith only [hlog,hh,hL2]
  · have he:T=∅:=Finset.not_nonempty_iff_eq_empty.mp hT
    change (T.card:ℝ)≤_
    rw [he];simp [sq_nonneg]

#print axioms lower_count_eventually
end
end WangMomentSharp
