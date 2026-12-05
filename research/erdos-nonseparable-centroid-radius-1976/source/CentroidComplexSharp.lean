module
public import CentroidSharpWitness
public import CentroidComplex
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section
namespace Erdos1976Centroid
open Finset Polynomial Complex
open scoped Classical BigOperators Convex
noncomputable section
set_option maxHeartbeats 500000

lemma realWitness_endpoints {n:ℕ}(x:Fin n→ℝ)(b:ℝ)
    (h:(rootPoly x).comp (Polynomial.C b*Polynomial.X)=Polynomial.Chebyshev.T ℝ (n:ℤ)) :
    distProd x (-b)=1 ∧ distProd x b=1 := by
  have hR:=congrArg (fun p:ℝ[X]=>p.eval 1) h
  have hL:=congrArg (fun p:ℝ[X]=>p.eval (-1)) h
  simp only [Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    mul_one,Polynomial.Chebyshev.T_eval_one] at hR
  simp only [Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    mul_neg,mul_one,Polynomial.Chebyshev.T_eval_neg_one,Int.cast_negOnePow_natCast] at hL
  constructor
  · rw [←abs_eval_rootPoly,hL,abs_pow]
    simp
  · rw [←abs_eval_rootPoly,hR,abs_one]

lemma realWitness_real_sublevel {n:ℕ}(hn:0<n){x:Fin n→ℝ}{b:ℝ}
    (hF:Feasible n x (-b) b)(hL:distProd x (-b)=1)(hR:distProd x b=1)
    {t:ℝ}(ht:distProd x t≤1) : t∈Set.Icc (-b) b := by
  have hpR (i:Fin n):0 < |b-x i| := by
    by_contra! hh
    have he:|b-x i|=0:=le_antisymm hh (abs_nonneg _)
    unfold distProd at hR
    rw [Finset.prod_eq_zero (mem_univ i) he] at hR
    norm_num at hR
  have hpL (i:Fin n):0 < |-b-x i| := by
    by_contra! hh
    have he:|-b-x i|=0:=le_antisymm hh (abs_nonneg _)
    unfold distProd at hL
    rw [Finset.prod_eq_zero (mem_univ i) he] at hL
    norm_num at hL
  have hne:(univ:Finset (Fin n)).Nonempty:=⟨⟨0,hn⟩,mem_univ _⟩
  constructor
  · by_contra! hh
    have hcmp (i:Fin n):|-b-x i| < |t-x i|:=by
      have ha: -b≤x i:=(hF.roots i).1
      rw [abs_of_nonpos (sub_nonpos.mpr ha),abs_of_nonpos (sub_nonpos.mpr (hh.le.trans ha))]
      linarith
    have hlt:=Finset.prod_lt_prod_of_nonempty₀ (fun i _=>hpL i) (fun i _=>hcmp i) hne
    change distProd x (-b)<distProd x t at hlt
    linarith
  · by_contra! hh
    have hcmp (i:Fin n):|b-x i| < |t-x i|:=by
      have ha:x i≤b:=(hF.roots i).2
      rw [abs_of_nonneg (sub_nonneg.mpr ha),abs_of_nonneg (sub_nonneg.mpr (ha.trans hh.le))]
      linarith
    have hlt:=Finset.prod_lt_prod_of_nonempty₀ (fun i _=>hpR i) (fun i _=>hcmp i) hne
    change distProd x b<distProd x t at hlt
    linarith

lemma ofReal_mem_distance {n:ℕ}{x:Fin n→ℝ}{t:ℝ}(ht:distProd x t≤1):
    (t:ℂ)∈distanceLemniscate (fun i=>(x i:ℂ)) := by
  change (∏i,‖(t:ℂ)-(x i:ℂ)‖)≤1
  simpa only [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,distProd] using ht

lemma real_part_distProd {n:ℕ}(x:Fin n→ℝ)(z:ℂ) :
    distProd x z.re≤∏i,‖z-(x i:ℂ)‖ := by
  unfold distProd
  apply Finset.prod_le_prod₀ (fun _ _=>abs_nonneg _)
  intro i _
  simpa only [Complex.sub_re,Complex.ofReal_re] using Complex.abs_re_le_norm (z-(x i:ℂ))

lemma vertical_segment_in_lemniscate {n:ℕ}{x:Fin n→ℝ}{z:ℂ}
    (hz:z∈distanceLemniscate (fun i=>(x i:ℂ))) :
    segment ℝ z (z.re:ℂ)⊆distanceLemniscate (fun i=>(x i:ℂ)) := by
  intro w hw
  obtain ⟨a,d,ha,hd,had,hw⟩:=hw
  have ha1:a≤1:=by linarith
  have hRe:w.re=z.re:=by
    rw [←hw]
    simp only [Complex.add_re,Complex.smul_re,Complex.ofReal_re,smul_eq_mul]
    nlinarith [congrArg (fun t:ℝ=>t*z.re) had]
  have hIm:w.im=a*z.im:=by
    rw [←hw]
    simp [Complex.add_im,Complex.ofReal_im]
  have hc (i:Fin n):‖w-(x i:ℂ)‖≤‖z-(x i:ℂ)‖:=by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,
      Complex.sub_re,Complex.sub_re,Complex.sub_im,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,hRe,hIm]
    have hs:a^2≤1:=by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha1)]
    have hp:=mul_nonneg (show 0≤1-a^2 by linarith) (sq_nonneg z.im)
    nlinarith
  change (∏i,‖w-(x i:ℂ)‖)≤1
  exact (Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun i _=>hc i)).trans hz

lemma real_segment_in_lemniscate {n:ℕ}{x:Fin n→ℝ}{b t:ℝ}
    (hb:0≤b)(hF:Feasible n x (-b) b)(ht:t∈Set.Icc (-b) b):
    segment ℝ (t:ℂ) 0⊆distanceLemniscate (fun i=>(x i:ℂ)) := by
  intro w hw
  obtain ⟨a,d,ha,hd,had,hw⟩:=hw
  have ha1:a≤1:=by linarith
  have ht' : a*t∈Set.Icc (-b) b:=by
    have h1:=mul_le_mul_of_nonneg_left ht.1 ha
    have h2:=mul_le_mul_of_nonneg_left ht.2 ha
    have h3:=mul_le_mul_of_nonneg_right ha1 hb
    constructor <;> nlinarith
  have he:w=((a*t:ℝ):ℂ):=by
    rw [←hw,smul_zero,add_zero,Complex.real_smul,Complex.ofReal_mul]
  rw [he]
  exact ofReal_mem_distance (hF.bound _ ht')

theorem realWitness_lemniscate_pathConnected {n:ℕ}(hn:0<n){x:Fin n→ℝ}{b:ℝ}
    (hb:0<b)(hF:Feasible n x (-b) b)(hL:distProd x (-b)=1)(hR:distProd x b=1):
    IsPathConnected (distanceLemniscate (fun i=>(x i:ℂ))) := by
  let K:=distanceLemniscate (fun i=>(x i:ℂ))
  have h0:0∈K:=by simpa using ofReal_mem_distance (hF.bound 0 ⟨by linarith,hb.le⟩)
  refine ⟨0,h0,?_⟩
  intro z hz
  have ht:distProd x z.re≤1 := (real_part_distProd x z).trans hz
  have htm:=realWitness_real_sublevel hn hF hL hR ht
  have hV:JoinedIn K z (z.re:ℂ):=JoinedIn.of_segment_subset (vertical_segment_in_lemniscate hz)
  have hW:JoinedIn K (z.re:ℂ) 0:=JoinedIn.of_segment_subset
    (real_segment_in_lemniscate hb.le hF htm)
  exact (hV.trans hW).symm

/-- A literal real-root complex polynomial attains the upper bound in
every positive degree, already in the connected subclass. -/
theorem nonseparable_centroid_sharp_witness {n:ℕ}(hn:0<n):
    ∃ r:Fin n→ℂ,∃z:ℂ, IsConnected (distanceLemniscate r) ∧
      NoSeparatingLine (distanceLemniscate r) ∧ z∈distanceLemniscate r ∧
      ‖z-centroid r‖^n=(2:ℝ)^(n-1) := by
  obtain ⟨b,hb,x,hF,hpow,hcomp⟩:=centered_interval_sharp_witness hn
  obtain ⟨hL,hR⟩:=realWitness_endpoints x b hcomp
  let r:Fin n→ℂ:=fun i=>(x i:ℂ)
  have hK:IsConnected (distanceLemniscate r):=
    (realWitness_lemniscate_pathConnected hn hb hF hL hR).isConnected
  have hc:centroid r=0:=by
    unfold centroid r
    rw [←Complex.ofReal_sum]
    simp [hF.mean_zero]
  have hz:(b:ℂ)∈distanceLemniscate r:=ofReal_mem_distance hR.le
  refine ⟨r,(b:ℂ),hK,nonseparable_of_preconnected hK.isPreconnected,hz,?_⟩
  rw [hc,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,hpow]

#print axioms nonseparable_centroid_sharp_witness

end
end Erdos1976Centroid
