module
public import UniCesaroAbelKernel
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset Set Real
open scoped BigOperators Classical
set_option maxHeartbeats 500000

def blockMean (N T:ℕ)(f:ℕ→ℂ):ℂ:=(1/(N:ℂ))*∑n∈Finset.Icc N T,f n

lemma block_card_le {N T:ℕ}(hT:T<2*N): (Finset.Icc N T).card≤N:=by
  rw [Nat.card_Icc]
  omega

lemma blockMean_norm_le {N T:ℕ}(hN:0<N)(hT:T<2*N)
    (f:ℕ→ℂ){B:ℝ}(hB:0≤B)(hf:∀n∈Finset.Icc N T,‖f n‖≤B):
    ‖blockMean N T f‖≤B:=by
  have hn:0<(N:ℝ):=by positivity
  unfold blockMean
  rw [norm_mul,norm_div,norm_one,Complex.norm_natCast]
  have hs:‖∑n∈Finset.Icc N T,f n‖≤(N:ℝ)*B:=by
    refine (norm_sum_le _ _).trans ?_
    calc
      _≤∑n∈Finset.Icc N T,B:=Finset.sum_le_sum hf
      _=((Finset.Icc N T).card:ℝ)*B:=by simp
      _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast block_card_le hT) hB
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq
    (by field_simp [hn.ne'])

lemma blockMean_add (N T:ℕ)(f g:ℕ→ℂ):
    blockMean N T (fun n=>f n+g n)=blockMean N T f+blockMean N T g:=by
  unfold blockMean
  rw [Finset.sum_add_distrib,mul_add]

lemma blockMean_sub (N T:ℕ)(f g:ℕ→ℂ):
    blockMean N T (fun n=>f n-g n)=blockMean N T f-blockMean N T g:=by
  unfold blockMean
  rw [Finset.sum_sub_distrib,mul_sub]

lemma blockMean_const_mul (N T:ℕ)(c:ℂ)(f:ℕ→ℂ):
    blockMean N T (fun n=>c*f n)=c*blockMean N T f:=by
  unfold blockMean
  rw [←Finset.mul_sum];ring

lemma blockMean_div (N T:ℕ)(c:ℂ)(f:ℕ→ℂ):
    blockMean N T (fun n=>f n/c)=blockMean N T f/c:=by
  unfold blockMean
  simp_rw [div_eq_mul_inv]
  rw [←Finset.sum_mul]
  ring

/-- Every partial consecutive geometric block has a uniform capped bound;
exactly resonant phases are handled by the trivial bound, not division. -/
theorem block_geometric_phase {N T:ℕ}(hN:0<N)(hT:N≤T)(hT2:T<2*N)(x:ℝ):
    ‖blockMean N T (fun n=>circlePhase ((n:ℝ)*x))‖≤4*phaseCap N x:=by
  have htriv:=blockMean_norm_le hN hT2 (fun n=>circlePhase ((n:ℝ)*x))
    (B:=1) (by norm_num) (fun n _=>le_of_eq (circlePhase_norm _))
  by_cases hx:phaseDist x≤1/(N:ℝ)
  · unfold phaseCap distCap
    rw [if_pos hx]
    linarith
  · have hd:0<phaseDist x:=lt_trans (by positivity) (lt_of_not_ge hx)
    have hchord:=circlePhase_chord x
    have hq:circlePhase x≠1:=by
      intro h
      rw [h,sub_self,norm_zero] at hchord
      exact (not_le_of_gt (show 0<2/Real.pi*phaseDist x by positivity)) hchord
    have hq0:0<‖1-circlePhase x‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hq.symm)
    have hn:0<(N:ℝ):=by positivity
    have hIcc:Finset.Icc N T=Finset.Ico N (T+1):=by
      ext k; simp only [Finset.mem_Icc,Finset.mem_Ico];omega
    unfold blockMean phaseCap distCap
    rw [if_neg hx]
    simp_rw [circlePhase_nat_mul]
    rw [hIcc,geom_sum_Ico' hq (show N≤T+1 by omega),norm_mul,norm_div,norm_one,
      Complex.norm_natCast,norm_div]
    have hnum:‖circlePhase x^N-circlePhase x^(T+1)‖≤2:=by
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_pow,norm_pow,circlePhase_norm,one_pow,one_pow]
      norm_num
    have h1: 2/‖1-circlePhase x‖≤Real.pi/phaseDist x:=by
      apply (div_le_div_iff₀ hq0 hd).mpr
      have h:=mul_le_mul_of_nonneg_left hchord Real.pi_pos.le
      field_simp [Real.pi_pos.ne'] at h
      nlinarith
    have h2:Real.pi/phaseDist x≤4/phaseDist x:=
      div_le_div_of_nonneg_right Real.pi_lt_four.le hd.le
    calc
      _≤(1/(N:ℝ))*(2/‖1-circlePhase x‖):=by gcongr
      _≤(1/(N:ℝ))*(4/phaseDist x):=mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _=_:=by ring

def aliasRowRemainder (n:ℕ)(ℓ:ℤ)(a:ℝ→ℂ)(θ φ:ℝ):ℂ:=
  let u:=wrapAngle (θ-φ)
  circlePhase (-2*(ℓ:ℝ)*(n:ℝ)*φ)*
    (aliasKernel n a u-aliasEndpoint n a u/(1-circlePhase u))

def phaseMinus (ℓ:ℤ)(θ u:ℝ):ℝ:=-2*(ℓ:ℝ)*θ+((2*ℓ-1:ℤ):ℝ)*u
def phasePlus (ℓ:ℤ)(θ u:ℝ):ℝ:=-2*(ℓ:ℝ)*θ+((2*ℓ+1:ℤ):ℝ)*u

lemma aliasOuter_phase (n:ℕ)(ℓ:ℤ)(θ φ:ℝ):
    circlePhase (-2*(ℓ:ℝ)*(n:ℝ)*φ)=
      circlePhase ((n:ℝ)*(-2*(ℓ:ℝ)*θ+2*(ℓ:ℝ)*wrapAngle (θ-φ))):=by
  let u:=wrapAngle (θ-φ)
  let m:ℤ:=2*ℓ*(n:ℤ)*wrapIndex (θ-φ)
  have he:-2*(ℓ:ℝ)*(n:ℝ)*φ=
      (n:ℝ)*(-2*(ℓ:ℝ)*θ+2*(ℓ:ℝ)*u)+2*Real.pi*(m:ℝ):=by
    dsimp [u,m,wrapAngle]
    push_cast
    ring
  rw [he,circlePhase_add,circlePhase_period,mul_one]

lemma aliasRowEndpoint_phase (n:ℕ)(ℓ:ℤ)(a:ℝ→ℂ)(θ φ:ℝ):
    circlePhase (-2*(ℓ:ℝ)*(n:ℝ)*φ)*aliasEndpoint n a (wrapAngle (θ-φ))=
      (a (-1)*circlePhase (wrapAngle (θ-φ)))*
        circlePhase ((n:ℝ)*phaseMinus ℓ θ (wrapAngle (θ-φ)))-
      a 1*circlePhase ((n:ℝ)*phasePlus ℓ θ (wrapAngle (θ-φ))):=by
  let u:=wrapAngle (θ-φ)
  let v:ℝ:=(n:ℝ)*(-2*(ℓ:ℝ)*θ+2*(ℓ:ℝ)*u)
  rw [aliasOuter_phase]
  change circlePhase v*aliasEndpoint n a u=_
  unfold aliasEndpoint
  change circlePhase v*(a (-1)*circlePhase ((1-(n:ℝ))*u)-
    a 1*circlePhase ((n:ℝ)*u))=_
  have hm:v+(1-(n:ℝ))*u=u+(n:ℝ)*phaseMinus ℓ θ u:=by
    dsimp [v,phaseMinus]
    push_cast
    ring
  have hp:v+(n:ℝ)*u=(n:ℝ)*phasePlus ℓ θ u:=by
    dsimp [v,phasePlus]
    push_cast
    ring
  calc
    _=a (-1)*circlePhase (v+(1-(n:ℝ))*u)-
        a 1*circlePhase (v+(n:ℝ)*u):=by rw [circlePhase_add,circlePhase_add];ring
    _=_:=by rw [hm,hp,circlePhase_add];ring

lemma aliasRow_decompose (n:ℕ)(ℓ:ℤ)(a:ℝ→ℂ)(θ φ:ℝ):
    aliasRow n ℓ a θ φ=
      ((a (-1)*circlePhase (wrapAngle (θ-φ)))*
          circlePhase ((n:ℝ)*phaseMinus ℓ θ (wrapAngle (θ-φ)))-
        a 1*circlePhase ((n:ℝ)*phasePlus ℓ θ (wrapAngle (θ-φ))))/
        (1-circlePhase (wrapAngle (θ-φ)))+
      aliasRowRemainder n ℓ a θ φ:=by
  unfold aliasRow aliasRowRemainder
  rw [←aliasKernel_wrap n a (θ-φ),←aliasRowEndpoint_phase]
  ring

lemma aliasRowRemainder_norm_le {n:ℕ}(hn:2≤n)(ℓ:ℤ)(a:ℝ→ℂ)(θ φ:ℝ)
    {L:ℝ}(hL:0≤L)
    (hLip:∀t v,|t|≤1→|v|≤1→‖a t-a v‖≤L* |t-v|)
    (hSec:∀t δ,0≤δ→|t-δ|≤1→|t+δ|≤1→
      ‖a (t+δ)-2*a t+a (t-δ)‖≤L*δ^2)
    (hu:circlePhase (wrapAngle (θ-φ))≠1):
    ‖aliasRowRemainder n ℓ a θ φ‖≤
      8*L/((n:ℝ)*‖1-circlePhase (wrapAngle (θ-φ))‖^2):=by
  unfold aliasRowRemainder
  rw [norm_mul,circlePhase_norm,one_mul]
  exact aliasKernel_remainder hn a _ hL hLip hSec hu

#print axioms block_geometric_phase
#print axioms aliasRow_decompose
end Erdos1991Cesaro.Uniform
