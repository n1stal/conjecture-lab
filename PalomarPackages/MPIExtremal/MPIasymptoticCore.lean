module
public import MPIlowerFinal
@[expose] public section
open Filter Topology
namespace MPI

lemma log_ratio_bounds (n:ℕ) (hn:0<n) :
    (1:ℝ)/((n:ℝ)+1)≤ell n ∧ ell n≤(1:ℝ)/n := by
  have h0:(0:ℝ)<n:=by positivity
  have h1:0<(n:ℝ)+1:=by positivity
  unfold ell
  push_cast
  constructor
  · have h:=Real.log_le_sub_one_of_pos (show 0<(n:ℝ)/((n:ℝ)+1) by positivity)
    rw [Real.log_div (ne_of_gt h0) (ne_of_gt h1)] at h
    have he:(1:ℝ)/((n:ℝ)+1)=1-(n:ℝ)/((n:ℝ)+1):=by field_simp; ring
    rw [he]
    linarith
  · have h:=Real.log_le_sub_one_of_pos (show 0<((n:ℝ)+1)/(n:ℝ) by positivity)
    rw [Real.log_div (ne_of_gt h1) (ne_of_gt h0)] at h
    have he:((n:ℝ)+1)/(n:ℝ)-1=(1:ℝ)/n:=by field_simp; ring
    linarith

lemma phi_lower_asym (n:ℕ) (hn:0<n) : Real.log (n:ℝ)-1≤phi n := by
  induction n with
  | zero=>omega
  | succ n ih=>
    by_cases he:n=0
    · subst n
      simp [phi]
    · have hpos:0<n:=by omega
      have hs:=ih hpos
      have hratio:ell n≤(1:ℝ)/n:=(log_ratio_bounds n hpos).2
      unfold ell at hratio
      push_cast at hratio
      have hnR:(0:ℝ)<n:=by positivity
      have hb := (le_div_iff₀ hnR).mp hratio
      have hrec:=phi_rec n
      push_cast at hrec ⊢
      apply (le_of_mul_le_mul_left _ (show 0<(n:ℝ)+1 by positivity))
      nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : 0≤(n:ℝ))]

lemma phi_upper_asym (n:ℕ) (hn:0<n) :
    (n:ℝ)*phi n≤(n:ℝ)*Real.log (n:ℝ)-n+1+Real.log (n:ℝ) := by
  induction n with
  | zero=>omega
  | succ n ih=>
    by_cases he:n=0
    · subst n
      simp [phi]
    · have hpos:0<n:=by omega
      have hs:=ih hpos
      have hratio:((1:ℝ)/((n:ℝ)+1))≤ell n:=(log_ratio_bounds n hpos).1
      unfold ell at hratio
      push_cast at hratio
      have hb := (div_le_iff₀ (show 0<(n:ℝ)+1 by positivity)).mp hratio
      have hrec:=phi_rec n
      push_cast at hrec ⊢
      nlinarith

lemma phi_error_bound (n:ℕ) (hn:0<n) :
    0≤phi n-Real.log (n:ℝ)+1 ∧
      phi n-Real.log (n:ℝ)+1 ≤ (1+Real.log (n:ℝ))/n := by
  refine ⟨by linarith [phi_lower_asym n hn],?_⟩
  apply (le_div_iff₀ (by positivity : (0:ℝ)<n)).mpr
  nlinarith [phi_upper_asym n hn]

noncomputable def phiError (n:ℕ):ℝ:=phi n-Real.log (n:ℝ)+1

lemma tendsto_phiError : Tendsto phiError atTop (𝓝 0) := by
  have hlog: Tendsto (fun x:ℝ=> Real.log x / x) atTop (𝓝 0) := by
    convert Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero using 1
    ext x; simp
  have hlogN:=hlog.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hone:=tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)
  have hu:Tendsto (fun n:ℕ=>(1+Real.log (n:ℝ))/n) atTop (𝓝 0):=by
    simpa only [add_div,zero_add,Function.comp_def] using hone.add hlogN
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact (phi_error_bound n (by omega)).1
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact (phi_error_bound n (by omega)).2

lemma tendsto_div_add_two (k:ℕ) (hk:0<k) :
    Tendsto (fun n:ℕ => n/k+2) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (k*m)] with n hn
  have h:= (Nat.le_div_iff_mul_le hk).2 (by simpa [Nat.mul_comm] using hn : m*k≤n)
  omega

lemma tendsto_q_ratio (k:ℕ) (hk:0<k) :
    Tendsto (fun n:ℕ=>((n/k+2:ℕ):ℝ)/n) atTop (𝓝 (1/(k:ℝ))) := by
  have hkR:(0:ℝ)<k:=by positivity
  have hone : Tendsto (fun _n:ℕ=>1/(k:ℝ)) atTop (𝓝 (1/(k:ℝ))) := tendsto_const_nhds
  have htwo := tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)
  have hBound:Tendsto (fun n:ℕ=>1/(k:ℝ)+2/(n:ℝ)) atTop (𝓝 (1/(k:ℝ))) :=by
    simpa only [add_zero] using hone.add htwo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hone hBound ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hq : n≤k*(n/k+2) := by
      have hrem:=Nat.mod_lt n hk
      have hd:=Nat.mod_add_div n k
      rw [Nat.mul_add]
      omega
    have hnR:(0:ℝ)<n:=by positivity
    apply (div_le_div_iff₀ hkR hnR).mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using hq : 1*n≤(n/k+2)*k)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hq:k*(n/k)≤n:=Nat.mul_div_le n k
    have hqR:(k:ℝ)*(n/k:ℕ)≤n:=by exact_mod_cast hq
    have hnR:(0:ℝ)<n:=by positivity
    push_cast
    rw [add_div]
    have hb : ((n/k:ℕ):ℝ)/(n:ℝ) ≤ 1/(k:ℝ) :=
      (div_le_div_iff₀ hnR hkR).mpr (by linarith)
    linarith

lemma tendsto_phi_ratio (k:ℕ) (hk:0<k) :
    Tendsto (fun n:ℕ=>Real.exp (phi n-phi (n/k+2))) atTop (𝓝 (k:ℝ)) := by
  have hkR:(0:ℝ)<k:=by positivity
  have ht1:=tendsto_phiError
  have ht2:=tendsto_phiError.comp (tendsto_div_add_two k hk)
  have htR: Tendsto (fun n:ℕ=> (n:ℝ)/((n/k+2:ℕ):ℝ)) atTop (𝓝 (k:ℝ)) :=by
    have hh := (tendsto_q_ratio k hk).inv₀ (by positivity : (1/(k:ℝ))≠0)
    convert hh using 1
    · ext n; exact (inv_div _ _).symm
    · simp
  have hExp:Tendsto (fun n:ℕ=>Real.exp (phiError n-phiError (n/k+2))) atTop (𝓝 1) :=by
    simpa only [sub_self,Real.exp_zero,Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp (ht1.sub ht2))
  have hh:=htR.mul hExp
  refine (show Tendsto (fun n:ℕ=> (n:ℝ)/((n/k+2:ℕ):ℝ)*Real.exp (phiError n-phiError (n/k+2))) atTop (𝓝 (k:ℝ)) by
    simpa using hh).congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hnR:(0:ℝ)<n:=by positivity
  have hqR:0<((n/k+2:ℕ):ℝ):=by positivity
  unfold phiError
  rw [←Real.exp_log (show 0<(n:ℝ)/((n/k+2:ℕ):ℝ) by positivity),←Real.exp_add,
    Real.log_div (ne_of_gt hnR) (ne_of_gt hqR)]
  congr 1
  ring

end MPI
