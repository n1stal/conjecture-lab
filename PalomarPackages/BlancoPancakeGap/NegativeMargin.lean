module

public import NegativeTail

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

theorem negA_large {n:ℕ}(hn:64≤ n):negA n cNeg< 0:=by
  let h:=harmonic (n-3)
  let s:=negS n
  let e:=negEPS n
  let c:=cNeg
  let N:=negDen n c
  let r:=((n:ℝ)-3)/((n:ℝ)-2)^2
  obtain ⟨h1,h2,h3,heN,hec,he⟩:=negative_large_bounds hn
  change 1≤ h at h1
  change h≤(5/64:ℝ)*(n:ℝ) at h2
  change s≤ h at h3
  change e*(n:ℝ)≤ 64/59 at heN
  change e≤ c at hec
  change 0< e at he
  have hnR:(64:ℝ)≤ n:=by exact_mod_cast hn
  have hn0:0<(n:ℝ):=by positivity
  have hn1:0<(n:ℝ)-1:=by linarith
  have hn2:0<(n:ℝ)-2:=by linarith
  have hc:0< c:=by norm_num [c,cNeg]
  have hc1:c< 1:=by norm_num [c,cNeg]
  have hN:0< N:=neg_N_pos (by omega) c hc1
  have hden:N≤(n:ℝ)-2:=by unfold N negDen;change _-c+e≤_;linarith
  have hce:1< c*(1+c):=by norm_num [c,cNeg]
  have hq:1/((n:ℝ)-2)≤ c*(1+c)/N:=by
    apply (div_le_div_iff₀ hn2 hN).mpr
    have hm:=mul_le_mul_of_nonneg_right hce.le hn2.le
    linarith
  have hq2:(1:ℝ)/((n:ℝ)-2)^2≤(c*(1+c)/N)^2:=by
    have hh:=pow_le_pow_left₀ (show 0≤(1:ℝ)/((n:ℝ)-2) by positivity) hq 2
    simpa [div_pow] using hh
  have hC:c^2≤((n:ℝ)-2)*c^2/N:=by
    apply (le_div_iff₀ hN).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hden (sq_nonneg c)]
  have hTail:=negTail_lower (show 4≤ n by omega)
  change ((n:ℝ)-3)*(h-1-2*e)≤ negTailSum n at hTail
  have hTL:=mul_le_mul_of_nonneg_left hTail (show 0≤(1:ℝ)/((n:ℝ)-2)^2 by positivity)
  have hTU:=mul_le_mul_of_nonneg_right hq2 (negTail_nonneg (n:=n))
  have hT:r*(h-1-2*e)≤(c*(1+c)/N)^2*negTailSum n:=by
    have heq:r*(h-1-2*e)=1/((n:ℝ)-2)^2*(((n:ℝ)-3)*(h-1-2*e)):=by unfold r;ring
    rw [heq]
    exact hTL.trans hTU
  have hID: e*((n:ℝ)-s)=1:=neg_eps_identity (by omega)
  have hES:e*(s-1)≤ e*(h-1):=mul_le_mul_of_nonneg_left (by linarith) he.le
  have hA:negA n cNeg≤-11129/1000000+e*(h-1)-r*(h-1-2*e):=by
    unfold negA
    change ((n:ℝ)-1)*e-c-((n:ℝ)-2)*c^2/N-(c*(1+c)/N)^2*negTailSum n≤_
    have hcc:1-c-c^2=-(11129/1000000:ℝ):=by norm_num [c,cNeg]
    nlinarith only [hC,hT,hID,hES,hcc]
  have hrEq:r=1/((n:ℝ)-1)-1/(((n:ℝ)-1)*((n:ℝ)-2)^2):=by unfold r;field_simp;ring
  have hre:r≤ 1/((n:ℝ)-1):=by rw [hrEq];linarith [show 0≤ 1/(((n:ℝ)-1)*((n:ℝ)-2)^2) by positivity]
  have hEd:e-1/((n:ℝ)-1)=(s-1)*e/((n:ℝ)-1):=by field_simp;linear_combination hID
  have hDiff:e-r≤(h-1)*e/((n:ℝ)-1)+1/(((n:ℝ)-1)*((n:ℝ)-2)^2):=by
    rw [hrEq]
    have hL:=div_le_div_of_nonneg_right hES hn1.le
    have hL':(s-1)*e/((n:ℝ)-1)≤(h-1)*e/((n:ℝ)-1):=by simpa [mul_comm e] using hL
    linarith only [hEd,hL']
  have hBound1:=mul_le_mul_of_nonneg_left hDiff (sub_nonneg.mpr h1)
  have hBound2:=mul_le_mul_of_nonneg_left hre (show 0≤ 2*e by positivity)
  have hBd:e*(h-1)-r*(h-1-2*e)≤
      ((h-1)^2+2)*e/((n:ℝ)-1)+(h-1)/(((n:ℝ)-1)*((n:ℝ)-2)^2):=by
    calc
      _=(h-1)*(e-r)+2*e*r:=by ring
      _≤(h-1)*((h-1)*e/((n:ℝ)-1)+1/(((n:ℝ)-1)*((n:ℝ)-2)^2))+2*e*(1/((n:ℝ)-1)):=add_le_add hBound1 hBound2
      _=_:=by ring
  have hfrac1:(n:ℝ)/((n:ℝ)-1)≤ 64/63:=by
    apply (div_le_iff₀ hn1).mpr
    linarith
  have hFracH:(h-1)/(n:ℝ)≤ 5/64:=by apply (div_le_iff₀ hn0).mpr;linarith
  have hFracH0:0≤(h-1)/(n:ℝ):=by positivity
  have hSq:((h-1)/(n:ℝ))^2≤(5/64:ℝ)^2:=pow_le_pow_left₀ hFracH0 hFracH 2
  have hNSq:(64:ℝ)^2≤(n:ℝ)^2:=pow_le_pow_left₀ (by norm_num) hnR 2
  have hInv:2/(n:ℝ)^2≤ 2/4096:=by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by norm_num at hNSq ⊢;exact hNSq)
  have hAcoef:((h-1)^2+2)/(n:ℝ)^2≤ 27/4096:=by
    rw [add_div,←div_pow]
    nlinarith only [hSq,hInv]
  have hP1:=mul_le_mul hAcoef heN (show 0≤ e*(n:ℝ) by positivity) (by norm_num :0≤(27/4096:ℝ))
  have hP2:=mul_le_mul hP1 hfrac1 (show 0≤(n:ℝ)/((n:ℝ)-1) by positivity) (by norm_num :0≤(27/4096:ℝ)*(64/59))
  have hErr1:((h-1)^2+2)*e/((n:ℝ)-1)≤ 27/3717:=by
    have heq:((h-1)^2+2)/(n:ℝ)^2*(e*(n:ℝ))*((n:ℝ)/((n:ℝ)-1))=
        ((h-1)^2+2)*e/((n:ℝ)-1):=by field_simp
    rw [heq] at hP2
    norm_num at hP2 ⊢
    exact hP2
  have hP3:=mul_le_mul hFracH hfrac1 (show 0≤(n:ℝ)/((n:ℝ)-1) by positivity) (by norm_num :0≤(5/64:ℝ))
  have hInv2:(1:ℝ)/((n:ℝ)-2)^2≤ 1/3844:=by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by
      have h62:(62:ℝ)≤(n:ℝ)-2:=by linarith
      nlinarith only [pow_le_pow_left₀ (by norm_num :0≤(62:ℝ)) h62 2])
  have hP4:=mul_le_mul hP3 hInv2 (show 0≤(1:ℝ)/((n:ℝ)-2)^2 by positivity)
      (by norm_num :0≤(5/64:ℝ)*(64/63))
  have hErr2:(h-1)/(((n:ℝ)-1)*((n:ℝ)-2)^2)≤ 5/(63*3844):=by
    have heq:(h-1)/(n:ℝ)*((n:ℝ)/((n:ℝ)-1))*(1/((n:ℝ)-2)^2)=
        (h-1)/(((n:ℝ)-1)*((n:ℝ)-2)^2):=by field_simp
    rw [heq] at hP4
    norm_num at hP4 ⊢
    exact hP4
  norm_num at hA hErr1 hErr2
  linarith only [hA,hBd,hErr1,hErr2]

#print axioms negA_large
end
end Pancake
