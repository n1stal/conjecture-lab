module
public import IntervalRelocation
public import IntervalJoukowski

@[expose] public section
noncomputable section
set_option maxHeartbeats 400000
namespace GhRaInterval2026
open Polynomial Finset
open scoped BigOperators Classical

theorem subsequence_chebyshev_large {m:ℕ} (hm:0<m) {z:ℂ}
    (hsize:16/(m:ℝ)^4≤‖z+2‖) (hcone:(z+2).re<‖z+2‖/2) :
    (3:ℝ)^(m^5)/2≤‖(intervalQ (m^7)).eval z‖ := by
  obtain ⟨u,hu,hur,hz⟩:=exists_joukowski z
  let ρ:=‖u‖
  have hρ:1≤ρ:=hur
  have hgeom:=joukowski_nonforward hu hur hz hcone
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hrad:2/(m:ℝ)^2≤ρ-1:=by
    apply (sq_le_sq₀ (by positivity) (sub_nonneg.mpr hρ)).1
    have hid:(2/(m:ℝ)^2)^2=4/(m:ℝ)^4:=by
      field_simp [hmR.ne'] <;> ring
    rw [hid]
    change 4/(m:ℝ)^4 ≤ (‖u‖-1)^2
    calc
      _ ≤ ‖z+2‖/4:=by
        apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).2
        convert hsize using 1 <;> ring
      _ ≤ _:=by linarith
  have hbern:=one_add_mul_sub_le_pow (a:=ρ) (n:=m^2)
    (by linarith : (-1:ℝ)≤ρ)
  have hmul:=mul_le_mul_of_nonneg_left hrad (show 0≤(m:ℝ)^2 by positivity)
  have hid:(m:ℝ)^2*(2/(m:ℝ)^2)=2:=by
    field_simp [hmR.ne']
  rw [hid] at hmul
  push_cast at hbern
  have hlarge:3≤ρ^(m^2):=by linarith
  have hlargeN:(3:ℝ)^(m^5)≤ρ^(m^7):=calc
    _ ≤ (ρ^(m^2))^(m^5):=pow_le_pow_left₀ (by norm_num) hlarge _
    _ = _:=by rw [←pow_mul]; congr 1; ring
  have htri:‖u^(m^7)‖≤‖u^(m^7)+(u⁻¹)^(m^7)‖+‖(u⁻¹)^(m^7)‖:=by
    calc
      ‖u^(m^7)‖ = ‖(u^(m^7)+(u⁻¹)^(m^7))-(u⁻¹)^(m^7)‖ := by
        congr 1
        ring
      _ ≤ _ := norm_sub_le (u^(m^7)+(u⁻¹)^(m^7)) ((u⁻¹)^(m^7))
  rw [norm_pow,norm_pow,norm_inv] at htri
  change ρ^(m^7)≤‖u^(m^7)+(u⁻¹)^(m^7)‖+(ρ⁻¹)^(m^7) at htri
  have hinv:ρ⁻¹≤1:=inv_le_one_of_one_le₀ hρ
  have hinvp:(ρ⁻¹)^(m^7)≤1:=pow_le_one₀ (by positivity) hinv
  have hq:‖(intervalQ (m^7)).eval z‖=‖u^(m^7)+(u⁻¹)^(m^7)‖:=by
    rw [intervalQ_eval_joukowski (m^7) hu hz,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  rw [hq]
  have hk:0<m^5:=pow_pos hm _
  have hthree: (3:ℝ)≤(3:ℝ)^(m^5):=le_self_pow₀ (by norm_num) hk.ne'
  linarith

theorem subsequence_nonforward_excluded {m:ℕ} (hm:0<m) {z:ℂ}
    (hsize:16/(m:ℝ)^4≤‖z+2‖)
    (hcone:(z+2).re<‖z+2‖/2)
    (hc:(16/17:ℝ)^(m^5)≤correction (m^7) (m^5) z)
    (hid:‖(endpointPolynomial (m^7) (m^5)).eval z‖=
      ‖(intervalQ (m^7)).eval z‖*correction (m^7) (m^5) z) :
    1<‖(endpointPolynomial (m^7) (m^5)).eval z‖ := by
  have hq:=subsequence_chebyshev_large hm hsize hcone
  have hprod: (3:ℝ)^(m^5)/2*(16/17:ℝ)^(m^5)≤
      ‖(intervalQ (m^7)).eval z‖*correction (m^7) (m^5) z :=
    mul_le_mul hq hc (by positivity) (norm_nonneg _)
  rw [hid]
  have heq:(3:ℝ)^(m^5)/2*(16/17:ℝ)^(m^5)=(48/17:ℝ)^(m^5)/2:=by
    rw [show (48/17:ℝ)=3*(16/17) by norm_num,mul_pow]
    ring
  rw [heq] at hprod
  have hp:(48/17:ℝ)≤(48/17:ℝ)^(m^5):=
    le_self_pow₀ (by norm_num) (pow_pos hm 5).ne'
  linarith

end GhRaInterval2026
