module
public import WangUpper
public import WangBipartite
public import WangCycleLower
public import WangCycleLimit
@[expose] public section
namespace WangRegular
open Filter Set
open scoped Topology
noncomputable section

theorem wang_limit_of_fourier
    (hphase:∀ m:ℕ,∀ (a:Fin (2*m+1)→ℝ),(∀i,|a i|≤1)→
      ‖∑i,phase m i*(a i:ℂ)‖≤B_g m)
    (hfourier:∀ m:ℕ,2≤m→∀ j:Fin (2*m+1),
      ∑i,phase m i*(coneProfile m (cycDist i j):ℂ)=phase m j*(A_g m:ℂ))
    (hAB:∀ᶠ m:ℕ in atTop,B_g m<A_g m)
    (hlim:Tendsto (fun m:ℕ=>((2*m+1:ℕ):ℝ)^2*
      (B_g m/(A_g m-B_g m))^2) atTop (𝓝 (Real.pi^2))) :
    Tendsto (fun m:ℕ=>((2*m+1:ℕ):ℝ)^3*regularGamma (2*m+1)) atTop
      (𝓝 (Real.pi^2)) := by
  classical
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [(tendsto_order.mp cycle_scaled_limit).1 a ha,
      Filter.eventually_ge_atTop 1] with m h₁ h₂
    exact h₁.trans_le (cycle_lower_seq m h₂)
  · intro a ha
    let c:ℝ:=(Real.pi^2+a)/2
    have hc:Real.pi^2<c:=by dsimp [c];linarith
    have hca:c<a:=by dsimp [c];linarith
    have hc0:0<c:=(sq_nonneg Real.pi).trans_lt hc
    have hev : ∀ᶠ m:ℕ in atTop,2≤m ∧ B_g m<A_g m ∧
        ((2*m+1:ℕ):ℝ)^2*(B_g m/(A_g m-B_g m))^2<c:=by
      filter_upwards [Filter.eventually_ge_atTop 2,hAB,(tendsto_order.mp hlim).2 c hc] with m h₁ h₂ h₃
      exact ⟨h₁,h₂,h₃⟩
    obtain ⟨M,hM⟩:=eventually_atTop.mp hev
    filter_upwards [Filter.eventually_ge_atTop M] with m hm
    have hg:0<((2*m+1:ℕ):ℝ)^3:=by positivity
    have H:regularGamma (2*m+1)≤c/((2*m+1:ℕ):ℝ)^3:=by
      unfold regularGamma
      apply csSup_le (regularValues_nonempty _)
      rintro x ⟨n,hn,G,d,hr,hodd,rfl⟩
      let : Nonempty (Fin n):=⟨⟨0,hn⟩⟩
      have hnR:0<(n:ℝ):=by exact_mod_cast hn
      by_cases h0:d=0
      · subst d
        have hmin:=graphMin_le_degree G 0 hr
        have hR:regularRatio G 0≤0:=by
          unfold regularRatio
          rw [Fintype.card_fin]
          exact div_nonpos_of_nonpos_of_nonneg (by simpa using hmin) hnR.le
        exact hR.trans (by positivity)
      by_cases he:∃v:Fin n,∃p:G.Walk v v,Odd p.length
      · obtain ⟨v,p,ho,hmin,hcy⟩:=exists_shortest_odd G he
        obtain ⟨k,hk⟩:=ho
        have hlen : p.length=2*k+1:=by omega
        have hge : 2*m+1≤p.length:=hodd v p hcy ⟨k,hk⟩
        have hmk:m≤k:=by omega
        have hkM:M≤k:=hm.trans hmk
        obtain ⟨hk2,hkAB,hkc⟩:=hM k hkM
        have hR:=regular_cycle_bound G p hlen hmin hk2 hr (Nat.pos_of_ne_zero h0)
          hkAB (hphase k) (hfourier k hk2)
        have hkg:0<((2*k+1:ℕ):ℝ):=by positivity
        have hkpow:0<((2*k+1:ℕ):ℝ)^3:=by positivity
        have Hk : (B_g k/(A_g k-B_g k))^2/((2*k+1:ℕ):ℝ)
          ≤ c/((2*k+1:ℕ):ℝ)^3:=by
          apply (le_div_iff₀ hkpow).mpr
          rw [div_mul_eq_mul_div]
          apply (div_le_iff₀ hkg).mpr
          nlinarith only [mul_le_mul_of_nonneg_left hkc.le hkg.le]
        have Hm : ((2*m+1:ℕ):ℝ)^3≤((2*k+1:ℕ):ℝ)^3:=by
          apply pow_le_pow_left₀ (by positivity)
          exact_mod_cast (show 2*m+1≤2*k+1 by omega)
        exact hR.trans (Hk.trans (div_le_div_of_nonneg_left hc0.le hg Hm))
      · have hno:=noOdd_signless_zero G d hr he
        have hR:regularRatio G d≤0:=by
          unfold regularRatio
          rw [Fintype.card_fin]
          exact div_nonpos_of_nonpos_of_nonneg hno hnR.le
        exact hR.trans (by positivity)
    have H':((2*m+1:ℕ):ℝ)^3*regularGamma (2*m+1)≤c:=by
      have HH:regularGamma (2*m+1)*((2*m+1:ℕ):ℝ)^3≤c:=(le_div_iff₀ hg).mp H
      simpa [mul_comm] using HH
    exact H'.trans_lt hca

#print axioms wang_limit_of_fourier
end
end WangRegular
