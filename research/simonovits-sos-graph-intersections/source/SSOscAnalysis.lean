module
public import SSOscLacunary
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section
namespace SSGraphIntersections
open Filter
open scoped Topology

/-- Elementary separation of a fixed-order positive subsequence from
a zero-accumulation subsequence. Rules out every *real* power law. -/
theorem no_real_power_law (f : ℕ → ℕ) (D : ℕ) (hD : 0<D)
    (hi : ∀ N:ℕ,∃ n≥N, 0<n ∧ n^6≤D*f n)
    (lo : ∀ Q N:ℕ,∃ n≥N, 0<n ∧ Q*f n≤n^6)
    (r c : ℝ) (hc:0<c) :
    ¬ Tendsto (fun n:ℕ=>(f n:ℝ)/(n:ℝ)^r) atTop (𝓝 c) := by
  intro hh
  have hdR : 0<(D:ℝ):=by exact_mod_cast hD
  by_cases hr : 6≤r
  · obtain ⟨Q,hQ⟩:=exists_nat_gt (2/c)
    have hQC:2<(Q:ℝ)*c :=(div_lt_iff₀ hc).mp hQ
    have hQp:0<(Q:ℝ):=lt_trans (div_pos (by norm_num) hc) hQ
    obtain ⟨N,hN⟩:=eventually_atTop.1 ((tendsto_order.1 hh).1 (c/2) (by linarith))
    obtain ⟨n,hn,hnp,hl⟩:=lo Q N
    have hnR : 0<(n:ℝ):=by exact_mod_cast hnp
    have hn1 : 1≤(n:ℝ):=by exact_mod_cast hnp
    have hpos:=Real.rpow_pos_of_pos hnR r
    have hmid : c/2*(n:ℝ)^r < (f n:ℝ) :=(lt_div_iff₀ hpos).mp (hN n hn)
    have h6 : (n:ℝ)^6≤(n:ℝ)^r :=by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 hr
    have hlow : (Q:ℝ)*(f n:ℝ)≤(n:ℝ)^6 :=by exact_mod_cast hl
    have hf:=mul_le_mul_of_nonneg_left h6 (show 0≤c/2 by linarith)
    have hh':=mul_lt_mul_of_pos_left (lt_of_le_of_lt hf hmid) hQp
    have hbig:=mul_lt_mul_of_pos_right hQC (pow_pos hnR 6)
    nlinarith only [hh',hbig,hlow]
  · have hα : 0<6-r :=by linarith
    have hg:Tendsto (fun n:ℕ=>(n:ℝ)^(6-r)) atTop atTop :=
      (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
    have hv:=hg.eventually_ge_atTop ((D:ℝ)*(c+1)+1)
    have hu:=(tendsto_order.1 hh).2 (c+1) (by linarith)
    obtain ⟨N,hN⟩:=eventually_atTop.1 (hv.and hu)
    obtain ⟨n,hn,hnp,hpeak⟩:=hi N
    obtain ⟨ha,hb⟩:=hN n hn
    have hnR : 0<(n:ℝ):=by exact_mod_cast hnp
    have hp:=Real.rpow_pos_of_pos hnR r
    have hb' : (f n:ℝ)<(c+1)*(n:ℝ)^r :=(div_lt_iff₀ hp).mp hb
    have hl : (n:ℝ)^6≤(D:ℝ)*(f n:ℝ) :=by exact_mod_cast hpeak
    have hs : (n:ℝ)^(6-r)*(n:ℝ)^r=(n:ℝ)^6 :=by
      rw [← Real.rpow_add hnR,sub_add_cancel]
      norm_num
    have ha':=mul_le_mul_of_nonneg_right ha hp.le
    have hb'':=mul_lt_mul_of_pos_left hb' hdR
    nlinarith only [ha',hb'',hs,hl,hp]
end SSGraphIntersections
#print axioms SSGraphIntersections.no_real_power_law
