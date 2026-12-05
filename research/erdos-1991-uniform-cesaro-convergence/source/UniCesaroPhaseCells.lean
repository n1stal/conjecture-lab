module
public import UniCesaroPhaseSquare

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset Set Real
open scoped BigOperators Classical
set_option maxHeartbeats 500000

lemma floor_interval_card {a b:ℝ}(hab:a≤b):
    ((Finset.Icc (⌊a⌋:ℤ) ⌊b⌋).card:ℝ)≤b-a+2:=by
  have he:((Finset.Icc (⌊a⌋:ℤ) ⌊b⌋).card:ℝ)=(⌊b⌋:ℝ)+1-(⌊a⌋:ℝ):=by
    exact_mod_cast Int.card_Icc_of_le ⌊a⌋ ⌊b⌋ (show ⌊a⌋≤⌊b⌋+1 by
      have h:=Int.floor_mono hab;omega)
  rw [he]
  linarith [Int.floor_le b,Int.lt_floor_add_one a]

/-- On an arbitrary real interval, the actual wrapped phase decomposes
into finitely many exactly linear distance-to-root cells. The total
squared sampled cap cost counts all these cells, including resonance. -/
theorem phase_square_interval {ι:Type*}(S:Finset ι)(x:ι→ℝ)
    {h l u:ℝ}(hh:0<h)(hlu:l≤u)(hs:separatedOn S x h)
    (hx:∀i∈S,l≤x i ∧ x i≤u)
    {N:ℕ}(hN:0<N)(A:ℝ){b:ℤ}(hb:b≠0):
    (∑i∈S,phaseCap N (A+(b:ℝ)*x i)^2)≤
      (|(b:ℝ)| * (u-l)/(2*Real.pi)+2)*(10/((N:ℝ)* |(b:ℝ)| * h)+6):=by
  classical
  let B:=|(b:ℝ)|
  have hb0:(b:ℝ)≠0:=by exact_mod_cast hb
  have hB:0<B:=abs_pos.mpr hb0
  let δ:ℝ:=1/((N:ℝ)*B)
  have hδ:0<δ:=by positivity
  let p:=A+(b:ℝ)*l
  let q:=A+(b:ℝ)*u
  let L:ℝ:=(min p q+Real.pi)/(2*Real.pi)
  let U:ℝ:=(max p q+Real.pi)/(2*Real.pi)
  let J:Finset ℤ:=Finset.Icc ⌊L⌋ ⌊U⌋
  let f:ι→ℤ:=fun i=>wrapIndex (A+(b:ℝ)*x i)
  have hLU:L≤U:=by dsimp [L,U];gcongr <;> exact min_le_max
  have hf:Set.MapsTo f (↑S:Set ι) (↑J:Set ℤ):=by
    intro i hi
    have he:=hx i hi
    have hz:min p q≤A+(b:ℝ)*x i ∧ A+(b:ℝ)*x i≤max p q:=by
      by_cases hb':0≤(b:ℝ)
      · have hpl:p≤A+(b:ℝ)*x i:=add_le_add le_rfl (mul_le_mul_of_nonneg_left he.1 hb')
        have hqu:A+(b:ℝ)*x i≤q:=add_le_add le_rfl (mul_le_mul_of_nonneg_left he.2 hb')
        exact ⟨(min_le_left p q).trans hpl,hqu.trans (le_max_right p q)⟩
      · have hb'':(b:ℝ)≤0:=le_of_not_ge hb'
        have hqu:q≤A+(b:ℝ)*x i:=add_le_add le_rfl (mul_le_mul_of_nonpos_left he.2 hb'')
        have hpl:A+(b:ℝ)*x i≤p:=add_le_add le_rfl (mul_le_mul_of_nonpos_left he.1 hb'')
        exact ⟨(min_le_right p q).trans hqu,hpl.trans (le_max_left p q)⟩
    apply Finset.mem_Icc.mpr
    constructor
    · apply Int.floor_mono
      dsimp [L];gcongr;exact hz.1
    · apply Int.floor_mono
      dsimp [U];gcongr;exact hz.2
  have hcard:(J.card:ℝ)≤B*(u-l)/(2*Real.pi)+2:=by
    have h:=floor_interval_card hLU
    have he: U-L=B*(u-l)/(2*Real.pi):=by
      dsimp [U,L]
      rw [←sub_div]
      congr 1
      by_cases hb':0≤(b:ℝ)
      · have hpq:p≤q:=by dsimp [p,q];gcongr
        rw [min_eq_left hpq,max_eq_right hpq]
        dsimp [B,p,q]
        rw [abs_of_nonneg hb'];ring
      · have hb'':(b:ℝ)≤0:=le_of_not_ge hb'
        have hpq:q≤p:=add_le_add le_rfl (mul_le_mul_of_nonpos_left hlu hb'')
        rw [min_eq_right hpq,max_eq_left hpq]
        dsimp [B,p,q]
        rw [abs_of_nonpos hb''];ring
    rw [he] at h
    exact h
  let F:ℤ→Finset ι:=fun m=>S.filter (fun i=>f i=m)
  have he:∀i∈S,phaseCap N (A+(b:ℝ)*x i)=
      distCap δ |x i-(2*Real.pi*(f i:ℝ)-A)/(b:ℝ)|:=by
    intro i hi
    unfold phaseCap
    rw [phase_root_eq A (x i) hb,distCap_scale hB]
    congr 1
    dsimp [δ,B];ring
  have hcell:∀m∈J,(∑i∈F m,phaseCap N (A+(b:ℝ)*x i)^2)≤
      10*δ/h+6:=by
    intro m hm
    have h:=separated_cap_square (F m) x hh hδ
      (separatedOn_subset hs (Finset.filter_subset _ _))
      (c:=(2*Real.pi*(m:ℝ)-A)/(b:ℝ))
    refine le_trans ?_ h
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i hi
    have hf':f i=m:=(Finset.mem_filter.mp hi).2
    rw [he i (Finset.mem_filter.mp hi).1,hf']
  have hsum:(∑i∈S,phaseCap N (A+(b:ℝ)*x i)^2)=
      ∑m∈J,∑i∈F m,phaseCap N (A+(b:ℝ)*x i)^2:=by
    symm
    exact Finset.sum_fiberwise_of_maps_to hf _
  rw [hsum]
  calc
    _≤∑m∈J,(10*δ/h+6):=Finset.sum_le_sum hcell
    _=(J.card:ℝ)*(10*δ/h+6):=by rw [Finset.sum_const,nsmul_eq_mul]
    _≤(B*(u-l)/(2*Real.pi)+2)*(10*δ/h+6):=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _=_:=by dsimp [δ,B];ring

/-- A full outer dyadic annulus is handled with a single Cauchy-Schwarz
bound; no harmonic/Diophantine exceptional sets remain. -/
theorem sampled_phase_annulus {M N:ℕ}(hN:2≤N)(hM:N≤M)
    (θ A:ℝ){b:ℤ}(hb:b≠0)(j:ℕ)
    (S:Finset (Fin (2*M)))
    (hx:∀i∈S,(4:ℝ)^j/(N:ℝ)≤|wrapAngle (θ-circleAngle i)| ∧
      |wrapAngle (θ-circleAngle i)|≤4*(4:ℝ)^j/(N:ℝ)):
    (Real.pi/(M:ℝ))*(∑i∈S,
      (phaseCap N (A+(b:ℝ)*wrapAngle (θ-circleAngle i)))/
      |wrapAngle (θ-circleAngle i)|)≤
        200*((1/2:ℝ)^j+|(b:ℝ)| * (2:ℝ)^j/(N:ℝ)):=by
  let x:Fin (2*M)→ℝ:=fun i=>wrapAngle (θ-circleAngle i)
  let B:=|(b:ℝ)|
  let p:ℝ:=(2:ℝ)^j
  let r:ℝ:=(4:ℝ)^j/(N:ℝ)
  let h:ℝ:=Real.pi/(M:ℝ)
  let f:Fin (2*M)→ℝ:=fun i=>phaseCap N (A+(b:ℝ)*x i)
  have hN0:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hM0:0<(M:ℝ):=by exact_mod_cast (show 0<M by omega)
  have hM':(N:ℝ)≤M:=by exact_mod_cast hM
  have hB0:0<B:=by
    dsimp [B];exact abs_pos.mpr (by exact_mod_cast hb)
  have hB1:1≤B:=by
    dsimp [B]
    rcases lt_or_gt_of_ne hb with h|h
    · have h' : b≤-1:=by omega
      have hh:(b:ℝ)≤-1:=by exact_mod_cast h'
      rw [abs_of_nonpos (by linarith)];linarith
    · have h':1≤b:=by omega
      have hh:(1:ℝ)≤(b:ℝ):=by exact_mod_cast h'
      rwa [abs_of_nonneg (by linarith)]
  have hp:0<p:=by positivity
  have hp1:1≤p:=one_le_pow₀ (by norm_num)
  have hr:0<r:=by positivity
  have hrel:r=p^2/(N:ℝ):=by
    dsimp [r,p];congr 1;rw [←pow_mul,mul_comm j,pow_mul];norm_num
  have hrM:1≤(M:ℝ)*r:=by
    rw [hrel,←mul_div_assoc]
    apply (le_div_iff₀ hN0).mpr
    have hp2:1≤p^2:=by nlinarith
    rw [one_mul]
    have hh:=mul_le_mul_of_nonneg_left hp2 hM0.le
    nlinarith
  have hh:0<h:=by positivity
  have hs:separatedOn S x h:=circleGrid_spacing (by omega) θ S
  have hbox:∀i∈S,-4*r≤x i ∧ x i≤4*r:=by
    intro i hi
    have h0:|x i|≤4*r:=(hx i hi).2.trans_eq (by dsimp [r];ring)
    simpa only [neg_mul] using abs_le.mp h0
  have hcard:(S.card:ℝ)≤10*(M:ℝ)*r:=by
    have h0:=separated_card_interval S x hh (show -4*r≤4*r by linarith) hs hbox
    have hpi:1≤Real.pi:=by linarith [Real.pi_gt_three]
    have h1:(4*r- -4*r)/h≤8*(M:ℝ)*r:=by
      dsimp [h]
      rw [div_div_eq_mul_div]
      apply (div_le_iff₀ Real.pi_pos).mpr
      have hp:=mul_le_mul_of_nonneg_right hpi (show 0≤8*(M:ℝ)*r by positivity)
      linarith
    linarith
  have hsumSq:(∑i∈S,f i^2)≤60*(1+B*r)*(1+(M:ℝ)/(N:ℝ)):=by
    have hbnd:=phase_square_interval S x hh (show -4*r≤4*r by linarith)
      hs hbox (show 0<N by omega) A hb
    have hleft:B*(4*r- -4*r)/(2*Real.pi)+2≤6*(1+B*r):=by
      have hpi:1≤Real.pi:=by linarith [Real.pi_gt_three]
      have h1:B*(4*r- -4*r)/(2*Real.pi)≤4*B*r:=by
        apply (div_le_iff₀ (show 0<2*Real.pi by positivity)).mpr
        nlinarith [mul_le_mul_of_nonneg_right hpi (show 0≤8*B*r by positivity)]
      calc
        _≤4*B*r+2:=add_le_add h1 le_rfl
        _≤6*(1+B*r):=by nlinarith [mul_nonneg hB0.le hr.le]
    have hright:10/((N:ℝ)*B*h)+6≤10*(1+(M:ℝ)/(N:ℝ)):=by
      dsimp [h]
      have hpi:1≤Real.pi:=by linarith [Real.pi_gt_three]
      have hprod:1≤B*Real.pi:=by nlinarith
      have h1:10/((N:ℝ)*B*(Real.pi/(M:ℝ)))≤10*(M:ℝ)/(N:ℝ):=by
        calc
          _=10*(M:ℝ)/((N:ℝ)*B*Real.pi):=by
            field_simp [hM0.ne',hN0.ne',hB0.ne',Real.pi_pos.ne'] <;> ring
          _≤_:=div_le_div_of_nonneg_left (by positivity) hN0
            (by nlinarith [mul_le_mul_of_nonneg_left hprod hN0.le])
      calc
        _≤10*(M:ℝ)/(N:ℝ)+6:=add_le_add h1 le_rfl
        _≤10*(1+(M:ℝ)/(N:ℝ)):=by ring_nf;norm_num
    exact hbnd.trans (by
      change (B*(4*r- -4*r)/(2*Real.pi)+2)*(10/((N:ℝ)*B*h)+6)≤_
      refine (mul_le_mul hleft hright (by positivity) (by positivity)).trans_eq ?_
      ring)
  have hC:=Finset.sum_mul_sq_le_sq_mul_sq S (fun _=>(1:ℝ)) f
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hC
  have hsum:(∑i∈S,f i)≤50*(M:ℝ)*r*(1+B*r)/p:=by
    have h0:0≤∑i∈S,f i:=Finset.sum_nonneg fun i _=>
      distCap_nonneg (by positivity) (phaseDist_nonneg _)
    have hbound: (S.card:ℝ)*(∑i∈S,f i^2)≤
        (50*(M:ℝ)*r*(1+B*r)/p)^2:=by
      have hfirst:1+(M:ℝ)/(N:ℝ)≤2*(M:ℝ)/(N:ℝ):=by
        have h1:1≤(M:ℝ)/(N:ℝ):=(le_div_iff₀ hN0).mpr (by simpa using hM')
        calc
          _≤(M:ℝ)/(N:ℝ)+(M:ℝ)/(N:ℝ):=add_le_add h1 le_rfl
          _=_:=by ring
      calc
        _≤(10*(M:ℝ)*r)*(60*(1+B*r)*(1+(M:ℝ)/(N:ℝ))):=
          mul_le_mul hcard hsumSq (Finset.sum_nonneg fun _ _=>sq_nonneg _) (by positivity)
        _≤(10*(M:ℝ)*r)*(60*(1+B*r)*(2*(M:ℝ)/(N:ℝ))):=by
          gcongr
        _≤(50*(M:ℝ)*r*(1+B*r)/p)^2:=by
          let H:ℝ:=1+B*r
          let α:ℝ:=((M:ℝ)*p/(N:ℝ))^2
          have hH:1≤H:=by dsimp [H];exact le_add_of_nonneg_right (by positivity)
          have hHs: H≤H^2:=by nlinarith [sq_nonneg (H-1)]
          have hscalar:1200*H≤2500*H^2:=by nlinarith [sq_nonneg H]
          calc
            _=α*(1200*H):=by
              change (10*(M:ℝ)*r)*(60*H*(2*(M:ℝ)/(N:ℝ)))=α*(1200*H)
              dsimp [α]
              rw [hrel]
              ring
            _≤α*(2500*H^2):=mul_le_mul_of_nonneg_left hscalar (by positivity)
            _=(50*(M:ℝ)*r*H/p)^2:=by
              dsimp [α]
              rw [hrel]
              field_simp [hN0.ne',hp.ne'] <;> ring
    have hsq:=hC.trans hbound
    exact le_of_pow_le_pow_left₀ (show (2:ℕ)≠0 by decide) (by positivity) hsq
  have hsumW: (∑i∈S,f i/ |x i|)≤(∑i∈S,f i)/r:=by
    rw [div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    exact (div_le_div_of_nonneg_left (distCap_nonneg (by positivity) (phaseDist_nonneg _))
      hr (hx i hi).1).trans_eq (by rw [div_eq_mul_inv]; rfl)
  change h*(∑i∈S,f i/ |x i|)≤_
  calc
    _≤h*((∑i∈S,f i)/r):=mul_le_mul_of_nonneg_left hsumW hh.le
    _≤h*((50*(M:ℝ)*r*(1+B*r)/p)/r):=by gcongr
    _=50*Real.pi*(1+B*r)/p:=by
      dsimp [h]
      field_simp [hM0.ne',hr.ne',hp.ne'] <;> ring
    _≤200*(1+B*r)/p:=by
      apply div_le_div_of_nonneg_right _ hp.le
      nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (show 0≤50*(1+B*r) by positivity)]
    _=_:=by
      rw [hrel]
      dsimp [p,B]
      rw [div_pow,one_pow]
      have hp':(2:ℝ)^j≠0:=by positivity
      field_simp [hN0.ne',hp'] <;> ring

#print axioms phase_square_interval
#print axioms sampled_phase_annulus
end Erdos1991Cesaro.Uniform
