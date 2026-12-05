module
public import KLRHarmonicCases
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
noncomputable section
namespace KLR2025
open Polynomial Finset Metric InnerProductSpace MeasureTheory Filter
open scoped Classical BigOperators Topology
set_option maxHeartbeats 600000

/-- The earlier finite Harnack growth argument can use a fourth-root
step count, which is enough for the exact leading asymptotic constant. -/
private theorem harmonic_quarter_growth (N:ℕ):
    (N:ℝ)+1<(3/2:ℝ)^(8*(N.sqrt.sqrt+1)) := by
  let s:=N.sqrt.sqrt
  let L:=2*(s+1)
  have hpow := one_add_mul_le_pow (a:=(1/2:ℝ)) (by norm_num) L
  have hpow' : (s:ℝ)+2≤(3/2:ℝ)^L := by
    have he:1+(L:ℝ)*(1/2)=(s:ℝ)+2:=by dsimp[L];push_cast;ring
    rw [he] at hpow
    norm_num at hpow ⊢
    exact hpow
  have h1:N+1≤(N.sqrt+1)^2:=Nat.succ_le_of_lt (by simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' N)
  have h2:N.sqrt+1≤(s+1)^2:=Nat.succ_le_of_lt (by simpa only [s,Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' N.sqrt)
  have h3:(N.sqrt+1)^2≤((s+1)^2)^2:=Nat.pow_le_pow_left h2 2
  have hNat:N+1≤(s+1)^4:=by
    exact h1.trans (h3.trans_eq (by rw [←pow_mul]))
  have h4:(N:ℝ)+1≤((s:ℝ)+1)^4:=by exact_mod_cast hNat
  have hlt:((s:ℝ)+1)^4<((s:ℝ)+2)^4:=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
  have h5:=pow_le_pow_left₀ (by positivity : (0:ℝ)≤(s:ℝ)+2) hpow' 4
  have he:8*(N.sqrt.sqrt+1)=L*4:=by dsimp[L,s];omega
  rw [he,pow_mul]
  exact (h4.trans_lt hlt).trans_le h5

theorem harmonic_positive_ball_quarter {v:ℂ→ℝ}{c:ℂ}{R:ℝ}{N:ℕ}
    (hR:0<R)(hv:HarmonicOnNhd v (Metric.closedBall c R))
    (ha:0<v c)(hM:∀z∈Metric.closedBall c R,v z≤((N:ℝ)+1)*v c):
    ∃x:ℂ,∃r:ℝ,0<r ∧ R^2/(4096*((N.sqrt:ℝ)+1))≤r^2 ∧
      Metric.ball x r⊆Metric.closedBall c R∩{z|0<v z} := by
  let J:=8*(N.sqrt.sqrt+1)
  have hJ:0<J:=by dsimp[J];positivity
  have hg:((N:ℝ)+1)*v c<(3/2:ℝ)^J*v c:=
    mul_lt_mul_of_pos_right (harmonic_quarter_growth N) ha
  obtain ⟨x,hx⟩:=harmonic_positive_ball_steps hJ hR hv ha hM hg
  let r:=R/(4*(J:ℝ))
  have hr:0<r:=by dsimp[r];positivity
  refine ⟨x,r,hr,?_,hx⟩
  have hs:((N.sqrt.sqrt:ℝ))^2≤(N.sqrt:ℝ):=by
    exact_mod_cast Nat.sqrt_le' N.sqrt
  have hden:(4*(J:ℝ))^2≤4096*((N.sqrt:ℝ)+1):=by
    dsimp[J]
    push_cast
    nlinarith [sq_nonneg ((N.sqrt.sqrt:ℝ)-1)]
  have h0:0<(4*(J:ℝ))^2:=by positivity
  rw [show r^2=R^2/(4*(J:ℝ))^2 by simp [r,div_pow]]
  exact div_le_div_of_nonneg_left (sq_nonneg R) h0 hden

/-- At bounded scaled lemniscate area, no fixed-radius harmonic disk
with a fixed positive center margin and linear degree bound can fit in
the strict sublevel by its entire positive sign set. -/
theorem eventually_no_harmonic_margin {t B R d C:ℝ}
    (ht0:0<t)(ht1:t<1)(hR:0<R)(hd:0<d)
    (a:∀n:ℕ,Fin n→ℂ)(hunit:∀n i,‖a n i‖≤1)
    (hA:∀ᶠ n : ℕ in atTop,(n:ℝ)*evalLemArea (rootPolynomial (a n)) t≤B) :
    ∀ᶠ n : ℕ in atTop,
      ¬∃v:ℂ→ℝ,∃c:ℂ,
        HarmonicOnNhd v (Metric.closedBall c R) ∧ d≤v c ∧
        (∀z∈Metric.closedBall c R,v z≤C*(n:ℝ)) ∧
        (∀z∈Metric.closedBall c R,0<v z→z∈evalLemSet (rootPolynomial (a n)) t) := by
  obtain ⟨K,hK⟩:=exists_nat_gt (C/d)
  have hCK:C<(K:ℝ)*d:=(div_lt_iff₀ hd).mp hK
  obtain ⟨L,hL⟩:=exists_nat_gt (max (4096*B/(Real.pi*R^2)) 1)
  have hL0:(0:ℝ)<L:=lt_trans (by norm_num) ((le_max_right _ _).trans_lt hL)
  have hLB:B<Real.pi*R^2*(L:ℝ)/4096:=by
    have hp:0<Real.pi*R^2:=by positivity
    have h:= (div_lt_iff₀ hp).mp ((le_max_left _ _).trans_lt hL)
    linarith
  filter_upwards [hA,eventually_ge_atTop (4*L^2*K+2*L+1)] with n hnA hnN
  have hn:0<n:=by omega
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn
  rintro ⟨v,c,hv,hvc,hM,hs⟩
  have hvc0:0<v c:=hd.trans_le hvc
  let N:=K*n
  have hM' (z:ℂ)(hz:z∈Metric.closedBall c R):v z≤((N:ℝ)+1)*v c:=by
    calc
      _≤C*(n:ℝ):=hM z hz
      _≤(K:ℝ)*d*(n:ℝ):=mul_le_mul_of_nonneg_right hCK.le hnR.le
      _≤(K:ℝ)*(v c)*(n:ℝ):=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvc (by positivity)) hnR.le
      _≤_:=by dsimp[N];push_cast;linarith [show 0≤v c from hvc0.le]
  obtain ⟨x,r,hr,hrsq,hball⟩:=harmonic_positive_ball_quarter hR hv hvc0 hM'
  have hsub:Metric.ball x r⊆evalLemSet (rootPolynomial (a n)) t:=by
    intro z hz
    exact hs z (hball hz).1 (hball hz).2
  have har:=ball_area_lower hr.le hsub (evalLemSet_disk_finite (hunit n) ht1.le)
  have hsN:(N.sqrt:ℝ)^2≤(K:ℝ)*(n:ℝ):=by
    have hh:=Nat.sqrt_le' N
    dsimp[N] at *
    exact_mod_cast hh
  have hnL4:4*(L:ℝ)^2*(K:ℝ)≤(n:ℝ):=by
    exact_mod_cast (show 4*L^2*K≤n by omega)
  have hnL2:2*(L:ℝ)≤(n:ℝ):=by exact_mod_cast (show 2*L≤n by omega)
  have hroot:(N.sqrt:ℝ)≤(n:ℝ)/(2*(L:ℝ)):=by
    apply (le_div_iff₀ (by positivity : 0<2*(L:ℝ))).mpr
    have hsq:(2*(L:ℝ)*(N.sqrt:ℝ))^2≤(n:ℝ)^2:=by
      have h1:=mul_le_mul_of_nonneg_left hsN (show 0≤(2*(L:ℝ))^2 by positivity)
      have h2:=mul_le_mul_of_nonneg_right hnL4 hnR.le
      nlinarith only [h1,h2]
    have h:= (sq_le_sq₀ (by positivity : 0≤2*(L:ℝ)*(N.sqrt:ℝ)) hnR.le).mp hsq
    linarith only [h,show 2*(L:ℝ)*(N.sqrt:ℝ)=(N.sqrt:ℝ)*(2*(L:ℝ)) by ring]
  have hone:1≤(n:ℝ)/(2*(L:ℝ)):=(le_div_iff₀ (by positivity)).mpr (by simpa using hnL2)
  have hden:(L:ℝ)*((N.sqrt:ℝ)+1)≤(n:ℝ):=by
    have hh: (N.sqrt:ℝ)+1≤(n:ℝ)/(L:ℝ):=by
      have he:(n:ℝ)/(2*(L:ℝ))+(n:ℝ)/(2*(L:ℝ))=(n:ℝ)/(L:ℝ):=by ring
      rw [←he]
      exact add_le_add hroot hone
    have hmul:((N.sqrt:ℝ)+1)*(L:ℝ)≤n:=(le_div_iff₀ hL0).mp hh
    simpa [mul_comm] using hmul
  have harea0:Real.pi*R^2/(4096*((N.sqrt:ℝ)+1))≤evalLemArea (rootPolynomial (a n)) t:=by
    calc
      _=Real.pi*(R^2/(4096*((N.sqrt:ℝ)+1))):=by ring
      _≤Real.pi*r^2:=mul_le_mul_of_nonneg_left hrsq Real.pi_pos.le
      _≤_:=har
  have hnarea := mul_le_mul_of_nonneg_left harea0 hnR.le
  have hcompare:Real.pi*R^2*(L:ℝ)/4096≤
      (n:ℝ)*(Real.pi*R^2/(4096*((N.sqrt:ℝ)+1))) := by
    let q:ℝ:=(N.sqrt:ℝ)+1
    have hq:0<q:=by dsimp[q];positivity
    have hh := mul_le_mul_of_nonneg_left hden (show 0≤Real.pi*R^2 by positivity)
    change Real.pi*R^2*(L:ℝ)/4096≤(n:ℝ)*(Real.pi*R^2/(4096*q))
    calc
      _=Real.pi*R^2*((L:ℝ)*q)/(4096*q):=by field_simp [hq.ne']
      _≤Real.pi*R^2*(n:ℝ)/(4096*q):=div_le_div_of_nonneg_right (by dsimp[q];exact hh) (by positivity)
      _=_:=by ring
  exact (not_lt_of_ge (hcompare.trans (hnarea.trans hnA))) hLB

#print axioms harmonic_positive_ball_quarter
#print axioms eventually_no_harmonic_margin
end KLR2025
