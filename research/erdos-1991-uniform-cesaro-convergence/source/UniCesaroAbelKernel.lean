module
public import UniCesaroAbelBase

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset Set Real
open scoped BigOperators Classical
set_option maxHeartbeats 500000

def aliasEndpoint (n:ℕ)(a:ℝ→ℂ)(u:ℝ):ℂ:=
  a (-1)*circlePhase ((1-(n:ℝ))*u)-a 1*circlePhase ((n:ℝ)*u)

lemma aliasSample_abs {n j:ℕ}(hn:0<n)(hj:j≤2*n-2):
    |((j:ℝ)+1-(n:ℝ))/(n:ℝ)|≤1:=by
  have hn':0<(n:ℝ):=by positivity
  have hj':(j:ℝ)+2≤2*(n:ℝ):=by
    exact_mod_cast (show j+2≤2*n by omega)
  have hj0:0≤(j:ℝ):=by positivity
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ hn').mpr
    linarith
  · apply (div_le_iff₀ hn').mpr
    linarith

theorem aliasKernel_norm_le {n:ℕ}(hn:0<n)(a:ℝ→ℂ)(u:ℝ)
    {L:ℝ}(hL:0≤L)(hNorm:∀t,|t|≤1→‖a t‖≤L):
    ‖aliasKernel n a u‖≤2*(n:ℝ)*L:=by
  rw [aliasKernel_reindex hn,norm_mul,circlePhase_norm,one_mul]
  have h:=finiteAbelSum_norm_le
    (fun j=>a (((j:ℝ)+1-(n:ℝ))/(n:ℝ))) (circlePhase_norm u) (2*n-1) hL
    (fun j hj=>hNorm _ (aliasSample_abs hn (by omega)))
  have hn':((2*n-1:ℕ):ℝ)≤2*(n:ℝ):=by
    exact_mod_cast (show 2*n-1≤2*n by omega)
  exact h.trans (mul_le_mul_of_nonneg_right hn' hL)

theorem aliasRow_norm_le {n:ℕ}(hn:0<n)(ℓ:ℤ)(a:ℝ→ℂ)(θ φ:ℝ)
    {L:ℝ}(hL:0≤L)(hNorm:∀t,|t|≤1→‖a t‖≤L):
    ‖aliasRow n ℓ a θ φ‖≤2*(n:ℝ)*L:=by
  unfold aliasRow
  rw [norm_mul,circlePhase_norm,one_mul]
  exact aliasKernel_norm_le hn a _ hL hNorm

theorem aliasKernel_twice_Abel {n:ℕ}(hn:2≤n)(a:ℝ→ℂ)(u:ℝ)
    {L:ℝ}(hL:0≤L)
    (hLip:∀t v,|t|≤1→|v|≤1→‖a t-a v‖≤L* |t-v|)
    (hSec:∀t δ,0≤δ→|t-δ|≤1→|t+δ|≤1→
      ‖a (t+δ)-2*a t+a (t-δ)‖≤L*δ^2):
    ‖(1-circlePhase u)^2*aliasKernel n a u-
      (1-circlePhase u)*aliasEndpoint n a u‖≤8*L/(n:ℝ):=by
  let q:=circlePhase u
  let K:ℕ:=2*n-2
  let x:ℕ→ℝ:=fun j=>((j:ℝ)+1-(n:ℝ))/(n:ℝ)
  let c:ℕ→ℂ:=fun j=>a (x j)
  let p:=circlePhase ((1-(n:ℝ))*u)
  have hn0:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hK:0<K:=by dsimp [K];omega
  have hK':K≤2*n:=by dsimp [K];omega
  have hK1:K+1=2*n-1:=by dsimp [K];omega
  have hX:∀j≤K,|x j|≤1:=fun j hj=>aliasSample_abs (by omega) hj
  have hstep:∀j,x (j+1)-x j=1/(n:ℝ):=by
    intro j
    dsimp [x]
    push_cast
    field_simp [hn0.ne'] <;> ring
  have hzero: x 0 - -1=1/(n:ℝ):=by
    dsimp [x]
    push_cast
    field_simp [hn0.ne'] <;> ring
  have hend:x K-1=-(1/(n:ℝ)):=by
    have hcast:(K:ℝ)=2*(n:ℝ)-2:=by
      dsimp [K];rw [Nat.cast_sub (by omega)];push_cast;ring
    dsimp [x]
    rw [hcast]
    field_simp [hn0.ne'] <;> ring
  have hE0:‖c 0-a (-1)‖≤L/(n:ℝ):=by
    have h:=hLip (x 0) (-1) (hX 0 (by omega)) (by norm_num)
    rw [hzero,abs_of_nonneg (by positivity)] at h
    simpa only [mul_one_div] using h
  have hE1:‖c K-a 1‖≤L/(n:ℝ):=by
    have h:=hLip (x K) 1 (hX K le_rfl) (by norm_num)
    rw [hend,abs_neg,abs_of_nonneg (by positivity)] at h
    simpa only [mul_one_div] using h
  have hD:∀j<K,‖abelDiff c j‖≤L/(n:ℝ):=by
    intro j hj
    have h:=hLip (x (j+1)) (x j) (hX _ (by omega)) (hX _ hj.le)
    rw [hstep,abs_of_nonneg (by positivity)] at h
    simpa only [abelDiff,c,mul_one_div] using h
  have hDD:∀j<K-1,‖abelDiff (abelDiff c) j‖≤L/(n:ℝ)^2:=by
    intro j hj
    have hp:x (j+1)+1/(n:ℝ)=x (j+2):=by
      have h:=hstep (j+1)
      change x (j+2)-x (j+1)=_ at h
      linarith
    have hm:x (j+1)-1/(n:ℝ)=x j:=by linarith [hstep j]
    have h:=hSec (x (j+1)) (1/(n:ℝ)) (by positivity)
      (by rw [hm];exact hX _ (by omega))
      (by rw [hp];exact hX _ (by omega))
    rw [hp,hm] at h
    have he:abelDiff (abelDiff c) j=a (x (j+2))-2*a (x (j+1))+a (x j):=by
      unfold abelDiff
      dsimp [c]
      ring
    rw [he]
    simpa only [div_pow,one_pow,mul_one_div] using h
  have h:=finiteAbel_twice (by omega:0<n) hK hK' c (q:=q)
    (circlePhase_norm u) hL (a (-1)) (a 1) hE0 hE1 hD hDD
  have hR:aliasKernel n a u=p*finiteAbelSum c q (K+1):=by
    rw [hK1,aliasKernel_reindex (by omega)]
  have hP:p*q^(K+1)=circlePhase ((n:ℝ)*u):=by
    dsimp [p,q]
    rw [←circlePhase_nat_mul,←circlePhase_add]
    congr 1
    rw [hK1,Nat.cast_sub (by omega)]
    push_cast
    ring
  have hE:aliasEndpoint n a u=p*(a (-1)-a 1*q^(K+1)):=by
    unfold aliasEndpoint
    rw [←hP]
    dsimp [p]
    ring
  rw [hR,hE]
  change ‖(1-q)^2*(p*finiteAbelSum c q (K+1))-
    (1-q)*(p*(a (-1)-a 1*q^(K+1)))‖≤_
  rw [show (1-q)^2*(p*finiteAbelSum c q (K+1))-
    (1-q)*(p*(a (-1)-a 1*q^(K+1)))=
    p*((1-q)^2*finiteAbelSum c q (K+1)-
      (1-q)*(a (-1)-a 1*q^(K+1))) by ring,norm_mul]
  dsimp [p]
  rw [circlePhase_norm,one_mul]
  exact h

/-- Literal complex remainder with a nonzero chord denominator. -/
theorem aliasKernel_remainder {n:ℕ}(hn:2≤n)(a:ℝ→ℂ)(u:ℝ)
    {L:ℝ}(hL:0≤L)
    (hLip:∀t v,|t|≤1→|v|≤1→‖a t-a v‖≤L* |t-v|)
    (hSec:∀t δ,0≤δ→|t-δ|≤1→|t+δ|≤1→
      ‖a (t+δ)-2*a t+a (t-δ)‖≤L*δ^2)
    (hu:circlePhase u≠1):
    ‖aliasKernel n a u-aliasEndpoint n a u/(1-circlePhase u)‖≤
      8*L/((n:ℝ)*‖1-circlePhase u‖^2):=by
  have h:=aliasKernel_twice_Abel hn a u hL hLip hSec
  let q:=1-circlePhase u
  have hq:q≠0:=sub_ne_zero.mpr hu.symm
  have hqnorm:0<‖q‖^2:=by positivity
  have he:q^2*(aliasKernel n a u-aliasEndpoint n a u/q)=
      q^2*aliasKernel n a u-q*aliasEndpoint n a u:=by
    field_simp [hq] <;> ring
  change ‖q^2*aliasKernel n a u-q*aliasEndpoint n a u‖≤_ at h
  rw [←he,norm_mul,norm_pow] at h
  change ‖aliasKernel n a u-aliasEndpoint n a u/q‖≤_
  apply (le_div_iff₀ (show 0<(n:ℝ)*‖q‖^2 by positivity)).mpr
  have hn0:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hb:‖q‖^2*‖aliasKernel n a u-aliasEndpoint n a u/q‖*(n:ℝ)≤8*L:=
    (le_div_iff₀ hn0).mp h
  nlinarith only [hb]

#print axioms aliasKernel_twice_Abel
#print axioms aliasKernel_remainder
end Erdos1991Cesaro.Uniform
