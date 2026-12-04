module
public import NLFTHalfProject
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

def dirKernel (D:ℕ)(z:ℂ):ℂ:=∑ j ∈ Finset.range (D+1),z^j
def harmonic (N:ℕ):ℝ:=∑ j ∈ Finset.range N,1/((j+1:ℕ):ℝ)

lemma harmonic_mono {a b:ℕ}(h:a≤b):harmonic a≤harmonic b := by
  unfold harmonic
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun j hj hja=>by positivity)

lemma harmonic_mul_le (n m:ℕ)(hn:1≤n)(hm:0<m):
    harmonic (n*m)≤harmonic m+(n:ℝ)-1 := by
  have hnm:m≤n*m:=by simpa using Nat.mul_le_mul_right m hn
  have he:n*m=m+(n-1)*m:=by rw [Nat.sub_mul,Nat.one_mul];omega
  unfold harmonic
  rw [he,Finset.sum_range_add]
  have hr:0<(m:ℝ):=by exact_mod_cast hm
  have ht:(∑ j ∈ Finset.range ((n-1)*m),1/((m+j+1:ℕ):ℝ))≤(n:ℝ)-1 := by
    calc
      _ ≤ ∑ _j ∈ Finset.range ((n-1)*m),1/(m:ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        exact one_div_le_one_div_of_le hr (by exact_mod_cast (show m≤m+j+1 by omega))
      _ = _ := by
        simp [nsmul_eq_mul,Nat.cast_sub hn]
        field_simp [hr.ne']
  linarith

lemma harmonic_pow_le (n E:ℕ)(hn:1≤n):
    harmonic (n^E)≤1+(E:ℝ)*((n:ℝ)-1) := by
  induction E with
  | zero => simp [harmonic]
  | succ E ih =>
    rw [pow_succ,mul_comm (n^E) n]
    have h:=harmonic_mul_le n (n^E) hn (by positivity)
    push_cast
    linarith

lemma root_pow_exp (N j:ℕ):
    root N^j=Complex.exp (Complex.I*((2*Real.pi*(j:ℝ)/(N:ℝ):ℝ):ℂ)) := by
  unfold root
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Exact chord lower bound on the actual equispaced sampling grid. -/
lemma root_chord_lower (N j:ℕ)(hj:0<j)(hjn:j<N):
    4*min (j:ℝ) ((N:ℝ)-(j:ℝ))/(N:ℝ)≤‖root N^j-1‖ := by
  have hN:0<N:=by omega
  have hNR:0<(N:ℝ):=by exact_mod_cast hN
  have hjR:0<(j:ℝ):=by exact_mod_cast hj
  have hjNR:(j:ℝ)<N:=by exact_mod_cast hjn
  let x:=Real.pi*(j:ℝ)/(N:ℝ)
  have hx0:0≤x:=by unfold x;positivity
  have hxπ:x≤Real.pi := by
    unfold x
    apply (div_le_iff₀ hNR).mpr
    exact mul_le_mul_of_nonneg_left hjNR.le Real.pi_pos.le
  rw [root_pow_exp,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    show 2*Real.pi*(j:ℝ)/(N:ℝ)/2=x by unfold x;ring]
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxπ))]
  by_cases h:j≤N-j
  · have hh:(2:ℝ)*(j:ℝ)≤N:=by exact_mod_cast (show 2*j≤N by omega)
    rw [min_eq_left (by linarith)]
    have hx:x≤Real.pi/2:=by
      unfold x
      apply (div_le_iff₀ hNR).mpr
      nlinarith [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]
    calc
      _ = 2*(2/Real.pi*x):=by unfold x;field_simp;ring
      _ ≤ _:=mul_le_mul_of_nonneg_left (Real.mul_le_sin hx0 hx) (by norm_num)
  · have hh:(N:ℝ)≤2*(j:ℝ):=by exact_mod_cast (show N≤2*j by omega)
    rw [min_eq_right (by linarith)]
    let y:=Real.pi-x
    have hy:0≤y:=by unfold y;linarith
    have hy':y≤Real.pi/2:=by
      unfold y x
      have hh:(N:ℝ)≤2*(j:ℝ):=by exact_mod_cast (show N≤2*j by omega)
      have H:Real.pi/2≤Real.pi*(j:ℝ)/(N:ℝ):=by
        apply (le_div_iff₀ hNR).mpr
        nlinarith [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]
      linarith
    have hs:Real.sin y=Real.sin x:=by unfold y;rw [Real.sin_pi_sub]
    calc
      _ = 2*(2/Real.pi*y):=by
        unfold y x
        field_simp
        ring
      _ ≤ 2*Real.sin y:=mul_le_mul_of_nonneg_left (Real.mul_le_sin hy hy') (by norm_num)
      _ = _:=by rw [hs]

lemma kernel_sample_bound (D N j:ℕ)(hj:0<j)(hjn:j<N):
    ‖dirKernel D (root N^j)‖≤(N:ℝ)/2*(1/(j:ℝ)+1/((N-j:ℕ):ℝ)) := by
  let m:=min j (N-j)
  have hm:0<m:=by dsimp [m];omega
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hNR:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  let z:=root N^j
  have hz:‖z‖=1:=sample_norm N j
  have hmEq:(m:ℝ)=min (j:ℝ) ((N:ℝ)-(j:ℝ)):=by dsimp [m];rw [Nat.cast_min,Nat.cast_sub hjn.le]
  have hch:4*(m:ℝ)/(N:ℝ)≤‖z-1‖:=by rw [hmEq];exact root_chord_lower N j hj hjn
  have hp:0<4*(m:ℝ)/(N:ℝ):=by positivity
  have hne:z≠1:=by intro h;rw [h,sub_self,norm_zero] at hch;linarith
  have hnum:‖z^(D+1)-1‖≤2 := by
    have ht:=norm_sub_le (z^(D+1)) (1:ℂ)
    rw [norm_pow,hz,one_pow,norm_one] at ht
    norm_num at ht ⊢
    exact ht
  change ‖dirKernel D z‖≤_
  unfold dirKernel
  rw [geom_sum_eq hne,norm_div]
  calc
    _ ≤ 2/‖z-1‖:=div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _ ≤ 2/(4*(m:ℝ)/(N:ℝ)):=div_le_div_of_nonneg_left (by norm_num) hp hch
    _ = (N:ℝ)/2*(1/(m:ℝ)):=by field_simp;ring
    _ ≤ _:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      by_cases h:j≤N-j
      · dsimp [m];rw [min_eq_left h];linarith [(by positivity : 0≤1/((N-j:ℕ):ℝ))]
      · dsimp [m];rw [min_eq_right (by omega)];linarith [(by positivity : 0≤1/(j:ℝ))]

lemma kernel_at_one (D:ℕ):‖dirKernel D 1‖=(D+1:ℕ) := by
  have he:dirKernel D 1=((D+1:ℕ):ℂ):=by simp [dirKernel]
  rw [he,Complex.norm_natCast]

/-- The genuine Dirichlet sum, with harmonic (not degree) growth. -/
theorem kernel_total_bound (D N:ℕ)(hN:2≤N)(hD:D+1≤N):
    (∑ j ∈ Finset.range N,‖dirKernel D (root N^j)‖)≤
      (N:ℝ)*(1+harmonic (N-1)) := by
  let f:ℕ→ℝ:=fun j=>‖dirKernel D (root N^j)‖
  have hsplit:(∑ j ∈ Finset.range N,f j)=(∑ j ∈ Finset.range (N-1),f (j+1))+f 0 := by
    have h:=Finset.sum_range_succ' f (N-1)
    rw [Nat.sub_add_cancel (by omega : 1≤N)] at h
    exact h
  change (∑ j ∈ Finset.range N,f j)≤_
  rw [hsplit]
  have h0:f 0≤(N:ℝ):=by
    dsimp [f]
    rw [pow_zero,kernel_at_one]
    exact_mod_cast hD
  have htail:(∑ j ∈ Finset.range (N-1),f (j+1))≤(N:ℝ)*harmonic (N-1) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (N-1),(N:ℝ)/2*(1/((j+1:ℕ):ℝ)+1/((N-(j+1):ℕ):ℝ)) := by
        apply Finset.sum_le_sum
        intro j hj
        exact kernel_sample_bound D N (j+1) (by omega) (by have:=Finset.mem_range.mp hj;omega)
      _ = _ := by
        rw [←Finset.mul_sum,Finset.sum_add_distrib]
        have he:(∑ j ∈ Finset.range (N-1),1/((N-(j+1):ℕ):ℝ))=harmonic (N-1) := by
          unfold harmonic
          calc
            _ = ∑ j ∈ Finset.range (N-1),1/((((N-1)-1-j)+1:ℕ):ℝ) := by
              apply Finset.sum_congr rfl
              intro j hj
              have h:=Finset.mem_range.mp hj
              congr 2
              omega
            _ = _:=Finset.sum_range_reflect (fun j=>1/((j+1:ℕ):ℝ)) (N-1)
        rw [he]
        unfold harmonic
        ring
  linarith [show (N:ℝ)*(1+harmonic (N-1))=(N:ℝ)+(N:ℝ)*harmonic (N-1) by ring]

#print axioms harmonic_pow_le
#print axioms root_chord_lower
#print axioms kernel_total_bound
end BaxterNLFT
end
