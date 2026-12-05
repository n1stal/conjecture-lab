module
public import KLRHarnack
public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section
noncomputable section
namespace KLR2025
open InnerProductSpace Metric
open scoped Classical
set_option maxHeartbeats 600000

/-- A finite Harnack growth argument; every disk and every maximum in
the proof is an actual disk and a maximum of the given harmonic function. -/
theorem harmonic_positive_ball_steps {v:ℂ→ℝ} {c:ℂ} {R M:ℝ}
    {J:ℕ} (hJ:0<J) (hR:0<R)
    (hv:HarmonicOnNhd v (Metric.closedBall c R))
    (ha:0<v c) (hM:∀z∈Metric.closedBall c R,v z≤M)
    (hg:M<(3/2:ℝ)^J*v c) :
    ∃x:ℂ,Metric.ball x (R/(4*(J:ℝ)))⊆
      Metric.closedBall c R∩{z|0<v z} := by
  let r:=R/(4*(J:ℝ))
  have hJR:(0:ℝ)<J:=by exact_mod_cast hJ
  have hr:0<r:=by dsimp[r];positivity
  have hscale:4*(J:ℝ)*r=R:=by dsimp[r];field_simp [hJR.ne']
  have hrad (j:ℕ) (hj:j≤J):2*(j:ℝ)*r≤R/2 := by
    have h':(j:ℝ)≤J:=by exact_mod_cast hj
    nlinarith [mul_le_mul_of_nonneg_right h' hr.le]
  change ∃x:ℂ,Metric.ball x r⊆Metric.closedBall c R∩{z|0<v z}
  by_contra hno
  have hbad (x:ℂ) (hx:Metric.ball x r⊆Metric.closedBall c R) :
      ∃ y∈Metric.ball x r,v y≤0 := by
    by_contra! h
    apply hno
    refine ⟨x,?_⟩
    intro y hy
    exact ⟨hx hy,h y hy⟩
  have grow (j:ℕ) (hj:j≤J) :
      ∃ x∈Metric.closedBall c (2*(j:ℝ)*r),
        (3/2:ℝ)^j*v c≤v x := by
    induction j with
    | zero =>
      refine ⟨c,?_,?_⟩
      · simp [Metric.mem_closedBall]
      · simp
    | succ j ih =>
      obtain ⟨x,hx,hxv⟩:=ih (by omega)
      have hj' : j+1≤J:=hj
      have hxrad:dist x c≤2*(j:ℝ)*r:=Metric.mem_closedBall.mp hx
      have hxpos:0<v x:=lt_of_lt_of_le (mul_pos (by positivity) ha) hxv
      have hB (z:ℂ) (hz:z∈Metric.closedBall x (2*r)) :
          z∈Metric.closedBall c (2*((j+1:ℕ):ℝ)*r) := by
        have htri:=dist_triangle z x c
        have hzrad:dist z x≤2*r:=Metric.mem_closedBall.mp hz
        apply Metric.mem_closedBall.mpr
        push_cast
        nlinarith
      have hBbig:Metric.closedBall x (2*r)⊆Metric.closedBall c R:=by
        intro z hz
        have hzr:=Metric.mem_closedBall.mp (hB z hz)
        have hh:=hrad (j+1) hj'
        apply Metric.mem_closedBall.mpr
        linarith
      have hsmall:Metric.ball x r⊆Metric.closedBall c R:=by
        intro y hy
        apply hBbig
        apply Metric.mem_closedBall.mpr
        have hh:=Metric.mem_ball.mp hy
        linarith
      obtain ⟨y,hy,hyv⟩:=hbad x hsmall
      have hne:(Metric.closedBall x (2*r)).Nonempty:=⟨x,Metric.mem_closedBall_self (by positivity)⟩
      obtain ⟨z,hz,hmax⟩:=
        (isCompact_closedBall x (2*r)).exists_isMaxOn hne (hv.continuousOn.mono hBbig)
      have hmax' (u:ℂ) (hu:u∈Metric.closedBall x (2*r)):v u≤v z :=
        isMaxOn_iff.mp hmax u hu
      let f:ℂ→ℝ:=fun u=>v z-v u
      have hf:HarmonicOnNhd f (Metric.closedBall x (2*r)):=
        (harmonicOnNhd_const (v z)).sub (hv.mono hBbig)
      have hf0 (u:ℂ) (hu:u∈Metric.closedBall x (2*r)):0≤f u :=
        sub_nonneg.mpr (hmax' u hu)
      have hy':y∈Metric.closedBall x ((2*r)/2):=by
        apply Metric.mem_closedBall.mpr
        have hh:=Metric.mem_ball.mp hy
        linarith
      have hH:=harmonic_harnack_three (show 0<2*r by positivity) hf hf0 hy'
      have hH':v z-v y≤3*(v z-v x):=hH
      have hzv:(3/2:ℝ)*v x≤v z:=by linarith
      refine ⟨z,hB z hz,?_⟩
      rw [pow_succ]
      calc
        _=(3/2:ℝ)*((3/2:ℝ)^j*v c):=by ring
        _≤(3/2:ℝ)*v x:=mul_le_mul_of_nonneg_left hxv (by norm_num)
        _≤_:=hzv
  obtain ⟨x,hx,hxv⟩:=grow J le_rfl
  have hxR:x∈Metric.closedBall c R:=by
    apply Metric.mem_closedBall.mpr
    have hh:=Metric.mem_closedBall.mp hx
    linarith [hrad J le_rfl]
  exact (not_lt_of_ge ((hM x hxR).trans' hxv)) hg

private theorem harmonic_growth_integer {n:ℕ} (hn:0<n) :
    (n:ℝ)+1<(3/2:ℝ)^(4*(n.sqrt+1)) := by
  let L:=2*(n.sqrt+1)
  have hpow := one_add_mul_le_pow (a:=(1/2:ℝ)) (by norm_num) L
  have hpow' : (n.sqrt:ℝ)+2≤(3/2:ℝ)^L := by
    have he:1+(L:ℝ)*(1/2)=(n.sqrt:ℝ)+2:=by dsimp[L];push_cast;ring
    rw [he] at hpow
    norm_num at hpow ⊢
    exact hpow
  have hsq := pow_le_pow_left₀ (by positivity : (0:ℝ)≤(n.sqrt:ℝ)+2) hpow' 2
  have he:4*(n.sqrt+1)=L*2:=by dsimp[L];omega
  rw [he,pow_mul]
  have hNat:n<(n.sqrt+1)^2:=by simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' n
  have hCast:(n:ℝ)+1≤((n.sqrt:ℝ)+1)^2:=by
    exact_mod_cast (Nat.succ_le_of_lt hNat)
  nlinarith

/-- Quantitative positive disk independent of any analytic asymptotic:
the radius squared is at least R²/(1024 n). -/
theorem harmonic_positive_ball {v:ℂ→ℝ} {c:ℂ} {R:ℝ} {n:ℕ}
    (hn:0<n) (hR:0<R) (hv:HarmonicOnNhd v (Metric.closedBall c R))
    (ha:0<v c) (hM:∀z∈Metric.closedBall c R,v z≤((n:ℝ)+1)*v c) :
    ∃x:ℂ,∃r:ℝ,0<r ∧ R^2/(1024*(n:ℝ))≤r^2 ∧
      Metric.ball x r⊆Metric.closedBall c R∩{z|0<v z} := by
  let J:=4*(n.sqrt+1)
  have hJ:0<J:=by dsimp[J];positivity
  have hg:((n:ℝ)+1)*v c<(3/2:ℝ)^J*v c:=
    mul_lt_mul_of_pos_right (harmonic_growth_integer hn) ha
  obtain ⟨x,hx⟩:=harmonic_positive_ball_steps hJ hR hv ha hM hg
  let r:=R/(4*(J:ℝ))
  have hr:0<r:=by dsimp[r];positivity
  refine ⟨x,r,hr,?_,hx⟩
  have hsNat:n.sqrt^2≤n:=Nat.sqrt_le' n
  have hs:(n.sqrt:ℝ)^2≤n:=by exact_mod_cast hsNat
  have hnR:(1:ℝ)≤n:=by exact_mod_cast hn
  have hden:(4*(J:ℝ))^2≤1024*(n:ℝ):=by
    dsimp[J]
    push_cast
    nlinarith [sq_nonneg ((n.sqrt:ℝ)-1)]
  have h0:0<(4*(J:ℝ))^2:=by positivity
  rw [show r^2=R^2/(4*(J:ℝ))^2 by simp [r,div_pow]]
  exact div_le_div_of_nonneg_left (sq_nonneg R) h0 hden

#print axioms harmonic_positive_ball_steps
#print axioms harmonic_positive_ball
end KLR2025
