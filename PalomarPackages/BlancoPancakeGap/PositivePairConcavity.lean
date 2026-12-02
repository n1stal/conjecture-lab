module

public import PositivePairCoords

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators
open Finset
noncomputable section
set_option maxHeartbeats 2000000

def tailNat (n d:ℕ)(x:ℕ→ℝ):ℝ :=∑j∈Ico (n+1-d) (n+1),x j
def windowNat (n d:ℕ)(x:ℕ→ℝ):ℝ :=∑a∈range (n-d),∑t∈range d,x (a+1+t)
def deltaF (n d:ℕ)(x:ℕ→ℝ):ℝ :=windowNat n d x-((n-d:ℕ):ℝ)*tailNat n d x

theorem window_diff {n d:ℕ}(hd:d< n)(x:ℕ→ℝ):
    windowNat n (d+1) x-windowNat n d x =
    (∑j∈Ico (d+1) n,x j)-∑j∈Ico (n-d) n,x j:=by
  have hdn:n-d=(n-(d+1))+1:=by omega
  unfold windowNat
  rw [hdn,sum_range_succ]
  simp_rw [sum_range_succ (fun t=> x (_+1+t)) d,sum_add_distrib]
  have he1:(∑a∈range (n-(d+1)),x (a+1+d))=∑j∈Ico (d+1) n,x j:=by
    rw [sum_Ico_eq_sum_range]
    apply sum_congr rfl
    intro i hi
    congr 1
    omega
  have he2:(∑t∈range d,x (n-(d+1)+1+t))=∑j∈Ico (n-d) n,x j:=by
    rw [sum_Ico_eq_sum_range]
    have h:n-(n-d)=d:=by omega
    rw [h]
    apply sum_congr rfl
    intro i hi
    congr 1
    omega
  rw [he1,he2,←hdn]
  ring

theorem window_second {n d:ℕ}(hd:1≤ d)(hdn:d< n)(x:ℕ→ℝ):
    windowNat n (d+1) x-2*windowNat n d x+windowNat n (d-1) x =
    -x d-x (n-d):=by
  have h1:=window_diff hdn x
  have h2:=window_diff (show d-1< n by omega) x
  have h: d-1+1=d:=by omega
  rw [h] at h2
  have hA:∑j∈Ico d n,x j=x d+∑j∈Ico (d+1) n,x j:=by
    rw [sum_eq_sum_Ico_succ_bot hdn]
  have hB:∑j∈Ico (n-d) n,x j=x (n-d)+∑j∈Ico (n-(d-1)) n,x j:=by
    have he:n-(d-1)=n-d+1:=by omega
    rw [he,sum_eq_sum_Ico_succ_bot (show n-d< n by omega)]
  linarith

theorem tail_diff {n d:ℕ}(hd:d< n)(x:ℕ→ℝ):
    tailNat n (d+1) x=tailNat n d x+x (n-d):=by
  unfold tailNat
  have ha:n+1-(d+1)=n-d:=by omega
  have hb:n+1-d=n-d+1:=by omega
  rw [ha,hb,sum_eq_sum_Ico_succ_bot (show n-d< n+1 by omega)]
  ring

theorem tail_second_weighted {n d:ℕ}(hd:1≤ d)(hdn:d< n)(x:ℕ→ℝ):
    ((n-(d+1):ℕ):ℝ)*tailNat n (d+1) x-2*((n-d:ℕ):ℝ)*tailNat n d x+
      ((n-(d-1):ℕ):ℝ)*tailNat n (d-1) x =
      (((n-d:ℕ):ℝ)-1)*x (n-d)-(((n-d:ℕ):ℝ)+1)*x (n-d+1):=by
  have h:=tail_diff hdn x
  have h2:=tail_diff (show d-1< n by omega) x
  rw [show d-1+1=d by omega,show n-(d-1)=n-d+1 by omega] at h2
  rw [show n-(d-1)=n-d+1 by omega]
  have hc:n-(d+1)=n-d-1:=by omega
  rw [hc,Nat.cast_sub (by omega :1≤ n-d),Nat.cast_one,Nat.cast_add,Nat.cast_one,h]
  linear_combination -(((n-d:ℕ):ℝ)+1)*h2

theorem eigen_delta {n j:ℕ}(hj:1≤ j)(hjn:j< n)(x:ℕ→ℝ)(c l:ℝ)
    (he:∀i,1≤ i→i≤ n→((i:ℝ)-l)*x i=c*tailNat n i x):
    ((j:ℝ)+1-l)*(x (j+1)-x j)=c*x (n-j)-x j:=by
  have h1:=he j hj hjn.le
  have h2:=he (j+1) (by omega) (by omega)
  rw [tail_diff hjn,Nat.cast_add,Nat.cast_one] at h2
  linear_combination h2-h1

theorem mirror_step {n j:ℕ}(hj:1≤ j)(hjn:2*(j+1)≤ n)(x:ℕ→ℝ)(c l:ℝ)
    (hc:0< c)(hc1:c< 1)(hl:l< 1)(hx:∀i,1≤ i→i≤ n→0< x i)
    (he:∀i,1≤ i→i≤ n→((i:ℝ)-l)*x i=c*tailNat n i x)
    (hbad:x j< c*x (n-j)):
    x (j+1)< c*x (n-(j+1)):=by
  have hjR:(1:ℝ)≤ j:=by exact_mod_cast hj
  have h0:=eigen_delta hj (by omega :j< n) x c l he
  have hden:0<(j:ℝ)+1-l:=by linarith
  have hdelta:0< x (j+1)-x j:=by
    have hmul:0<((j:ℝ)+1-l)*(x (j+1)-x j):=by linarith
    exact pos_of_mul_pos_right hmul hden.le
  have hsmall:x (j+1)< c*x (n-j):=by
    have hh:=mul_pos (show 0<(j:ℝ)-l by linarith) hdelta
    nlinarith only [h0,hh]
  have hk:1≤ n-j-1:=by omega
  have hklt:n-j-1< n:=by omega
  have hmir:=eigen_delta hk hklt x c l he
  rw [show n-j-1+1=n-j by omega,show n-(n-j-1)=j+1 by omega] at hmir
  have hkR:(1:ℝ)≤(n-j-1:ℕ):=by exact_mod_cast hk
  have hnextPos:=hx (j+1) (by omega) (by omega)
  have hfarPos:=hx (n-j) (by omega) (by omega)
  have hprod1:c*x (j+1)< x (j+1):=by nlinarith only [mul_pos (sub_pos.mpr hc1) hnextPos]
  have hprod2:c*x (n-j)< x (n-j):=by nlinarith only [mul_pos (sub_pos.mpr hc1) hfarPos]
  have hfar:c*x (j+1)< x (n-j):=hprod1.trans (hsmall.trans hprod2)
  have hFarDiff:0< x (n-j-1)-x (n-j):=by
    have hM:0<(((n-j-1:ℕ):ℝ)-l)*(x (n-j-1)-x (n-j)):=by nlinarith only [hmir,hfar]
    exact pos_of_mul_pos_right hM (by linarith)
  have hfar2:c*x (n-j)< c*x (n-j-1):=mul_lt_mul_of_pos_left (by linarith) hc
  rw [show n-(j+1)=n-j-1 by omega]
  exact hsmall.trans hfar2

theorem mirror_mid {n j:ℕ}(hj:1≤ j)(hmid:j=n/2)(x:ℕ→ℝ)(c l:ℝ)
    (_hc:0< c)(hc1:c< 1)(hl:l< 1)(hx:∀i,1≤ i→i≤ n→0< x i)
    (he:∀i,1≤ i→i≤ n→((i:ℝ)-l)*x i=c*tailNat n i x):
    c*x (n-j)≤ x j:=by
  by_cases h:n=2*j
  · rw [show n-j=j by omega]
    exact mul_le_of_le_one_left (hx j hj (by omega)).le hc1.le
  · have hh:n=2*j+1:=by omega
    have hd:=eigen_delta hj (by omega :j< n) x c l he
    rw [show n-j=j+1 by omega] at hd ⊢
    have hJ:(1:ℝ)≤ j:=by exact_mod_cast hj
    have h1:=hx (j+1) (by omega) (by omega)
    have hmul:0<(1-c)*x (j+1):=mul_pos (sub_pos.mpr hc1) h1
    have hD:(j:ℝ)-l> 0:=by linarith
    have hdec:x (j+1)< x j:=by
      by_contra hbad
      have hnon:=mul_nonneg hD.le (show 0≤ x (j+1)-x j by linarith)
      nlinarith only [hd,hmul,hnon]
    exact (mul_le_of_le_one_left h1.le hc1.le).trans hdec.le

theorem mirror_nonneg {n j:ℕ}(hj:1≤ j)(hjn:2*j≤ n)(x:ℕ→ℝ)(c l:ℝ)
    (hc:0< c)(hc1:c< 1)(hl:l< 1)(hx:∀i,1≤ i→i≤ n→0< x i)
    (he:∀i,1≤ i→i≤ n→((i:ℝ)-l)*x i=c*tailNat n i x):
    c*x (n-j)≤ x j:=by
  by_contra hbad
  have h0:x j< c*x (n-j):=lt_of_not_ge hbad
  have hprop:∀t:ℕ,j+t≤ n/2→x (j+t)< c*x (n-(j+t)):=by
    intro t
    induction t with
    | zero => intro _; simpa using h0
    | succ t ih =>
      intro ht
      have h:=mirror_step (show 1≤ j+t by omega) (show 2*(j+t+1)≤ n by omega) x c l hc hc1 hl hx he (ih (by omega))
      simpa [Nat.add_assoc,Nat.succ_eq_add_one] using h
  have hh:=hprop (n/2-j) (by omega)
  rw [show j+(n/2-j)=n/2 by omega] at hh
  exact (not_lt_of_ge (mirror_mid (show 1≤ n/2 by omega) rfl x c l hc hc1 hl hx he)) hh

theorem deltaF_concave {n d:ℕ}(hd:1≤ d)(hdn:d< n)(x:ℕ→ℝ)(c l:ℝ)
    (hc:0< c)(hc1:c< 1)(hl:0< l)(hl1:l< 1)(hx:∀i,1≤ i→i≤ n→0< x i)
    (hmean:l≤(1-c)*((n:ℝ)+1)/2)
    (he:∀i,1≤ i→i≤ n→((i:ℝ)-l)*x i=c*tailNat n i x):
    deltaF n (d+1) x-2*deltaF n d x+deltaF n (d-1) x< 0:=by
  let j:=n-d
  have hj:1≤ j:=by dsimp[j];omega
  have hjn:j< n:=by dsimp[j];omega
  have hjR:(1:ℝ)≤ j:=by exact_mod_cast hj
  have hdlt:0< x d:=hx d hd hdn.le
  have hjlt:0< x j:=hx j hj hjn.le
  have hEq:=eigen_delta hj hjn x c l he
  rw [show n-j=d by dsimp[j];omega] at hEq
  have hW:=window_second hd hdn x
  have hT:=tail_second_weighted hd hdn x
  have hdiff:deltaF n (d+1) x-2*deltaF n d x+deltaF n (d-1) x =
      -(1-c)*x d+l*(x (j+1)-x j):=by
    unfold deltaF
    change windowNat n (d+1) x-2*windowNat n d x+windowNat n (d-1) x=-x d-x j at hW
    change _=((j:ℝ)-1)*x j-((j:ℝ)+1)*x (j+1) at hT
    linear_combination hW-hT+hEq
  rw [hdiff]
  by_cases hsmall:2*j≤ n
  · have hM:=mirror_nonneg hj hsmall x c l hc hc1 hl1 hx he
    rw [show n-j=d by dsimp[j];omega] at hM
    have hden:0<(j:ℝ)+1-l:=by linarith
    have hΔ:x (j+1)-x j≤ 0:=by
      by_contra h
      have hm:=mul_pos hden (lt_of_not_ge h)
      linarith [hEq]
    have hneg:=mul_nonpos_of_nonneg_of_nonpos hl.le hΔ
    have hpos:=mul_pos (sub_pos.mpr hc1) hdlt
    linarith
  · have h2:(n:ℝ)+1≤ 2*((j:ℝ)+1):=by exact_mod_cast (show n+1≤ 2*(j+1) by omega)
    have hB:l≤(1-c)*((j:ℝ)+1):=by
      have hh:=mul_le_mul_of_nonneg_left (show ((n:ℝ)+1)/2≤(j:ℝ)+1 by linarith) (sub_nonneg.mpr hc1.le)
      nlinarith only [hmean,hh]
    have hden:0<(j:ℝ)+1-l:=by linarith
    have hp:l*c≤(1-c)*((j:ℝ)+1-l):=by nlinarith only [hB]
    have heq:((j:ℝ)+1-l)*(l*(x (j+1)-x j))=(l*c)*x d-l*x j:=by linear_combination l*hEq
    have hmul:=mul_le_mul_of_nonneg_right hp hdlt.le
    have hstrict:((j:ℝ)+1-l)*(l*(x (j+1)-x j))<((j:ℝ)+1-l)*((1-c)*x d):=by
      nlinarith only [heq,hmul,mul_pos hl hjlt]
    have hlt:=lt_of_mul_lt_mul_left hstrict hden.le
    linarith

theorem strict_concave_inside {n:ℕ}(F:ℕ→ℝ)(_hn:2≤ n)
    (h0:F 0=0)(hN:F n=0)
    (hC:∀d,1≤ d→d< n→F (d+1)-2*F d+F (d-1)< 0):
    ∀d,1≤ d→d< n→0< F d:=by
  intro d hd hdn
  by_contra hbad
  have hd0:F d≤ 0:=le_of_not_gt hbad
  obtain ⟨j,hj,hmin⟩:=Finset.exists_min_image (range (n+1)) F (by simp)
  have hjn:j≤ n:=by have :=mem_range.mp hj;omega
  have hmd:F j≤ F d:=hmin d (mem_range.mpr (by omega))
  have hchoose:∃k:ℕ,1≤ k∧k< n∧∀i,i≤ n→F k≤ F i:=by
    by_cases hJ:1≤ j∧j< n
    · exact ⟨j,hJ.1,hJ.2,fun i hi=> hmin i (mem_range.mpr (by omega))⟩
    · have h:j=0∨j=n:=by omega
      have hj0:F j=0:=by rcases h with h|h <;> rw[h] <;> assumption
      have hD:F d=0:=by linarith
      refine ⟨d,hd,hdn,?_⟩
      intro i hi
      rw [hD,←hj0]
      exact hmin i (mem_range.mpr (by omega))
  obtain ⟨k,hk,hkn,hK⟩:=hchoose
  have ha:=hK (k+1) (by omega)
  have hb:=hK (k-1) (by omega)
  linarith [hC k hk hkn]

theorem deltaF_pos {n:ℕ}(hn:2≤ n)(x:ℕ→ℝ)(c l:ℝ)
    (hc:0< c)(hc1:c< 1)(hl:0< l)(hl1:l< 1)(hx:∀i,1≤ i→i≤ n→0< x i)
    (hmean:l≤(1-c)*((n:ℝ)+1)/2)
    (he:∀i,1≤ i→i≤ n→((i:ℝ)-l)*x i=c*tailNat n i x):
    ∀d,1≤ d→d< n→0< deltaF n d x:=by
  apply strict_concave_inside _ hn
  · simp [deltaF,windowNat,tailNat]
  · simp [deltaF,windowNat,tailNat]
  · intro d hd hdn
    exact deltaF_concave hd hdn x c l hc hc1 hl hl1 hx hmean he

#print axioms deltaF_pos
end
end Pancake
