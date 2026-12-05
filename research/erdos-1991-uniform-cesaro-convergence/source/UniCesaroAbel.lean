module
public import UniCesaroAbelGeometric

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset Set Real
open scoped BigOperators Classical
set_option maxHeartbeats 500000

lemma aliasBlock_near {N T:ℕ}(hN:2≤N)(hT2:T<2*N)
    (ℓ:ℤ)(a:ℝ→ℂ)(θ φ:ℝ){L:ℝ}(hL:0≤L)
    (hNorm:∀u,|u|≤1→‖a u‖≤L):
    ‖blockMean N T (fun n=>aliasRow n ℓ a θ φ)‖≤4*(N:ℝ)*L:=by
  apply blockMean_norm_le (by omega) hT2 _ (by positivity)
  intro n hn
  have hn':=Finset.mem_Icc.mp hn
  have h:=aliasRow_norm_le (show 0<n by omega) ℓ a θ φ hL hNorm
  have hcast:(n:ℝ)≤2*(N:ℝ):=by exact_mod_cast (show n≤2*N by omega)
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_right hcast hL])

/-- The literal averaged alias away from its near-diagonal region, retaining
both nonzero integer phase slopes and the second Abel error. -/
theorem aliasBlock_far {N T:ℕ}(hN:2≤N)(hT:N≤T)(hT2:T<2*N)
    (ℓ:ℤ)(a:ℝ→ℂ)(θ φ:ℝ){L:ℝ}(hL:0≤L)
    (hNorm:∀u,|u|≤1→‖a u‖≤L)
    (hLip:∀u v,|u|≤1→|v|≤1→‖a u-a v‖≤L* |u-v|)
    (hSec:∀u δ,0≤δ→|u-δ|≤1→|u+δ|≤1→
      ‖a (u+δ)-2*a u+a (u-δ)‖≤L*δ^2)
    (hfar:1/(N:ℝ)< |wrapAngle (θ-φ)|):
    let u:=wrapAngle (θ-φ)
    ‖blockMean N T (fun n=>aliasRow n ℓ a θ φ)‖≤
      8*L*(phaseCap N (phaseMinus ℓ θ u)/ |u|+
        phaseCap N (phasePlus ℓ θ u)/ |u|)+
        32*L/((N:ℝ)* |u|^2):=by
  let u:=wrapAngle (θ-φ)
  let q:=1-circlePhase u
  let f:ℕ→ℂ:=fun n=>circlePhase ((n:ℝ)*phaseMinus ℓ θ u)
  let g:ℕ→ℂ:=fun n=>circlePhase ((n:ℝ)*phasePlus ℓ θ u)
  let c:=a (-1)*circlePhase u
  let d:=a 1
  let r:ℕ→ℂ:=fun n=>aliasRowRemainder n ℓ a θ φ
  have hN0:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hu:0< |u|:=lt_trans (by positivity) hfar
  have hchord:2/Real.pi* |u|≤‖q‖:=by
    have h:=circlePhase_chord (θ-φ)
    rw [←circlePhase_wrap (θ-φ)] at h
    exact h
  have hqhalf:|u| / 2≤‖q‖:=by
    refine le_trans ?_ hchord
    have hpi:1/2≤2/Real.pi:=by
      apply (le_div_iff₀ Real.pi_pos).mpr
      linarith [Real.pi_lt_four]
    simpa only [div_eq_mul_inv,mul_comm,one_mul] using
      mul_le_mul_of_nonneg_right hpi hu.le
  have hq:0<‖q‖:=lt_of_lt_of_le (by positivity) hqhalf
  have hqne:circlePhase u≠1:=by
    intro h
    have he:q=0:=by simp [q,h]
    rw [he,norm_zero] at hq
    exact (lt_irrefl _) hq
  have he: blockMean N T (fun n=>aliasRow n ℓ a θ φ)=
      (c*blockMean N T f-d*blockMean N T g)/q+blockMean N T r:=by
    have hh:(fun n=>aliasRow n ℓ a θ φ)=
        fun n=>(c*f n-d*g n)/q+r n:=by
      funext n
      exact aliasRow_decompose n ℓ a θ φ
    rw [hh,blockMean_add,blockMean_div,blockMean_sub,blockMean_const_mul,
      blockMean_const_mul]
  have hc:‖c‖≤L:=by
    dsimp [c]
    rw [norm_mul,circlePhase_norm,mul_one]
    exact hNorm (-1) (by norm_num)
  have hd:‖d‖≤L:=hNorm 1 (by norm_num)
  have hf:=block_geometric_phase (by omega:0<N) hT hT2 (phaseMinus ℓ θ u)
  have hg:=block_geometric_phase (by omega:0<N) hT hT2 (phasePlus ℓ θ u)
  have hs1:‖c*blockMean N T f‖≤4*L*phaseCap N (phaseMinus ℓ θ u):=by
    rw [norm_mul]
    exact (mul_le_mul hc hf (norm_nonneg _) hL).trans_eq (by ring)
  have hs2:‖d*blockMean N T g‖≤4*L*phaseCap N (phasePlus ℓ θ u):=by
    rw [norm_mul]
    exact (mul_le_mul hd hg (norm_nonneg _) hL).trans_eq (by ring)
  have hnum:‖c*blockMean N T f-d*blockMean N T g‖≤
      4*L*(phaseCap N (phaseMinus ℓ θ u)+phaseCap N (phasePlus ℓ θ u)):=by
    refine (norm_sub_le _ _).trans ?_
    nlinarith only [hs1,hs2]
  have hep:‖(c*blockMean N T f-d*blockMean N T g)/q‖≤
      8*L*(phaseCap N (phaseMinus ℓ θ u)/ |u|+
        phaseCap N (phasePlus ℓ θ u)/ |u|):=by
    rw [norm_div]
    calc
      _≤(4*L*(phaseCap N (phaseMinus ℓ θ u)+phaseCap N (phasePlus ℓ θ u)))/‖q‖:=
        div_le_div_of_nonneg_right hnum hq.le
      _≤(4*L*(phaseCap N (phaseMinus ℓ θ u)+phaseCap N (phasePlus ℓ θ u)))/(|u| / 2):=
        div_le_div_of_nonneg_left (by
          apply mul_nonneg (by positivity)
          exact add_nonneg (distCap_nonneg (by positivity) (phaseDist_nonneg _))
            (distCap_nonneg (by positivity) (phaseDist_nonneg _))) (by positivity) hqhalf
      _=_:=by field_simp [hu.ne'] <;> ring
  have hr:‖blockMean N T r‖≤8*L/((N:ℝ)*‖q‖^2):=by
    apply blockMean_norm_le (by omega) hT2 _ (by positivity)
    intro n hn
    have hmem:=Finset.mem_Icc.mp hn
    have h:=aliasRowRemainder_norm_le (hN.trans hmem.1) ℓ a θ φ hL hLip hSec hqne
    have hNn:(N:ℝ)≤n:=by exact_mod_cast hmem.1
    exact h.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hNn (sq_nonneg _)))
  have hr':‖blockMean N T r‖≤32*L/((N:ℝ)* |u|^2):=by
    refine hr.trans ?_
    have hs: (|u| / 2)^2≤‖q‖^2:=pow_le_pow_left₀ (by positivity) hqhalf 2
    calc
      _≤8*L/((N:ℝ)*(|u| / 2)^2):=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hs hN0.le)
      _=_:=by field_simp [hu.ne',hN0.ne'] <;> ring
  change ‖blockMean N T (fun n=>aliasRow n ℓ a θ φ)‖≤_
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hep hr')

lemma odd_slope_abs (ℓ:ℤ):
    |((2*ℓ-1:ℤ):ℝ)|≤2*(ℓ.natAbs:ℝ)+1 ∧
    |((2*ℓ+1:ℤ):ℝ)|≤2*(ℓ.natAbs:ℝ)+1:=by
  have hcast:|(ℓ:ℝ)|=(ℓ.natAbs:ℝ):=by
    calc
      _=((|ℓ|:ℤ):ℝ):=by rw [Int.cast_abs]
      _=_:=by rw [←Int.natCast_natAbs,Int.cast_natCast]
  constructor
  · push_cast
    calc
      _≤|2*(ℓ:ℝ)|+|(1:ℝ)|:=by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (2*(ℓ:ℝ)) (-(1:ℝ))
      _=_:=by rw [abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ)),abs_one,hcast]
  · push_cast
    calc
      _≤|2*(ℓ:ℝ)|+|(1:ℝ)|:=abs_add_le _ _
      _=_:=by rw [abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ)),abs_one,hcast]

/-- Full uniform sampled TV bound for the actual finite frequency alias
kernel, all real θ, all integer aliases including zero, all consecutive
partial blocks, and all M≥N≥2. No exceptional angles or limiting grid. -/
theorem partial_alias_bound:
    ∃ C:ℝ,0<C ∧
      ∀ {N M T:ℕ}(hN:2≤N)(hM:N≤M)(hT:N≤T)(hT2:T<2*N)
        (θ:ℝ)(ℓ:ℤ)(a:ℝ→ℂ)(L:ℝ)(hL:0≤L)
        (hNorm:∀u,|u|≤1→‖a u‖≤L)
        (hLip:∀u v,|u|≤1→|v|≤1→‖a u-a v‖≤L* |u-v|)
        (hSec:∀u δ,0≤δ→|u-δ|≤1→|u+δ|≤1→
          ‖a (u+δ)-2*a u+a (u-δ)‖≤L*δ^2),
        (Real.pi/(M:ℝ))*∑ i:Fin (2*M),‖(1/(N:ℂ))*
          ∑n∈Finset.Icc N T,aliasRow n ℓ a θ (circleAngle i)‖≤
            C*L*(1+(ℓ.natAbs:ℝ))^2:=by
  refine ⟨50000,by norm_num,?_⟩
  intro N M T hN hM hT hT2 θ ℓ a L hL hNorm hLip hSec
  let h:ℝ:=Real.pi/(M:ℝ)
  let U:Finset (Fin (2*M)):=univ
  let x:Fin (2*M)→ℝ:=fun i=>wrapAngle (θ-circleAngle i)
  let B:Fin (2*M)→ℝ:=fun i=>‖blockMean N T (fun n=>aliasRow n ℓ a θ (circleAngle i))‖
  let A:ℝ:=-2*(ℓ:ℝ)*θ
  let P:Finset (Fin (2*M)):=U.filter (fun i=>|x i|≤1/(N:ℝ))
  let Q:Finset (Fin (2*M)):=U.filter (fun i=>1/(N:ℝ)< |x i|)
  let f:Fin (2*M)→ℝ:=sampledPhaseWeight (N:=N) θ A (2*ℓ-1)
  let g:Fin (2*M)→ℝ:=sampledPhaseWeight (N:=N) θ A (2*ℓ+1)
  let r:Fin (2*M)→ℝ:=fun i=>1/((N:ℝ)* |x i|^2)
  have hh:0<h:=div_pos Real.pi_pos (by exact_mod_cast (show 0<M by omega))
  have hnear:h*(∑i∈P,B i)≤40*L:=by
    have hs: (∑i∈P,B i)≤(P.card:ℝ)*(4*(N:ℝ)*L):=by
      calc
        _≤∑i∈P,4*(N:ℝ)*L:=Finset.sum_le_sum (fun i _=>
          aliasBlock_near hN hT2 ℓ a θ (circleAngle i) hL hNorm)
        _=_:=by simp
    have hcount:=sampled_near_count hN hM θ
    have hcount':h*(N:ℝ)*(P.card:ℝ)≤10:=hcount
    calc
      _≤h*((P.card:ℝ)*(4*(N:ℝ)*L)):=mul_le_mul_of_nonneg_left hs hh.le
      _=4*L*(h*(N:ℝ)*(P.card:ℝ)):=by ring
      _≤_:=by nlinarith [mul_le_mul_of_nonneg_left hcount' (show 0≤4*L by positivity)]
  have hfar:h*(∑i∈Q,B i)≤
      8*L*(1200*(1+|((2*ℓ-1:ℤ):ℝ)|)+1200*(1+|((2*ℓ+1:ℤ):ℝ)|))+
        32*L*34:=by
    have hp:∀i∈Q,B i≤8*L*(f i+g i)+32*L*r i:=by
      intro i hi
      have hi':1/(N:ℝ)< |x i|:=(Finset.mem_filter.mp hi).2
      have hb:=aliasBlock_far hN hT hT2 ℓ a θ (circleAngle i) hL hNorm hLip hSec hi'
      dsimp [B,f,g,sampledPhaseWeight,phaseMinus,phasePlus,A,r,x] at hb ⊢
      convert hb using 1 <;> ring
    have hsum:=Finset.sum_le_sum hp
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_add_distrib] at hsum
    have hf:h*(∑i∈Q,f i)≤1200*(1+|((2*ℓ-1:ℤ):ℝ)|):=
      sampled_phase_bound hN hM θ A (show (2*ℓ-1:ℤ)≠0 by omega)
    have hg:h*(∑i∈Q,g i)≤1200*(1+|((2*ℓ+1:ℤ):ℝ)|):=
      sampled_phase_bound hN hM θ A (show (2*ℓ+1:ℤ)≠0 by omega)
    have hr:h*(∑i∈Q,r i)≤34:=sampled_far_square hN hM θ
    calc
      _≤h*(8*L*((∑i∈Q,f i)+(∑i∈Q,g i))+32*L*(∑i∈Q,r i)):=
        mul_le_mul_of_nonneg_left hsum hh.le
      _=8*L*(h*(∑i∈Q,f i)+h*(∑i∈Q,g i))+32*L*(h*(∑i∈Q,r i)):=by ring
      _≤_:=add_le_add (mul_le_mul_of_nonneg_left (add_le_add hf hg) (by positivity))
        (mul_le_mul_of_nonneg_left hr (by positivity))
  have he:(∑i∈U,B i)=(∑i∈P,B i)+(∑i∈Q,B i):=by
    symm
    dsimp [P,Q]
    simpa only [not_le] using Finset.sum_filter_add_sum_filter_not U
      (fun i=>|x i|≤1/(N:ℝ)) B
  change h*(∑i∈U,B i)≤_
  rw [he,mul_add]
  refine (add_le_add hnear hfar).trans ?_
  have hs:=odd_slope_abs ℓ
  let l:ℝ:=(ℓ.natAbs:ℝ)
  have hl:0≤l:=by positivity
  have h1:1200*(1+|((2*ℓ-1:ℤ):ℝ)|)+1200*(1+|((2*ℓ+1:ℤ):ℝ)|)≤
      4800*(1+l):=by dsimp [l];linarith [hs.1,hs.2]
  calc
    _≤40*L+8*L*(4800*(1+l))+32*L*34:=by
      nlinarith [mul_le_mul_of_nonneg_left h1 (show 0≤8*L by positivity)]
    _≤50000*L*(1+l):=by nlinarith
    _≤50000*L*(1+l)^2:=by
      have hsq:1+l≤(1+l)^2:=by nlinarith
      exact mul_le_mul_of_nonneg_left hsq (by positivity)

#print axioms partial_alias_bound
end Erdos1991Cesaro.Uniform
