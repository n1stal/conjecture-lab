module
public import CentroidScalarFinal
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace Erdos1976Centroid
open Finset Complex
open scoped BigOperators Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 500000

/-- The filled unit lemniscate of an actual monic polynomial, including
each root occurrence and its Euclidean distance. -/
def distanceLemniscate {n:ℕ}(x:Fin n→ℂ):Set ℂ:=
  {z|∏i,‖z-x i‖≤1}

def centroid {n:ℕ}(x:Fin n→ℂ):ℂ:=(∑i,x i)/(n:ℂ)

def projection (e z:ℂ):ℝ:=(conj e*z).re

/-- No genuine affine line orthogonal to a unit direction can avoid K
while leaving points of K on both open sides. -/
def NoSeparatingLine (K:Set ℂ):Prop:=
  ∀e:ℂ,‖e‖=1→∀t:ℝ,
    (∃a∈K,projection e a<t)→(∃b∈K,t<projection e b)→
      ∃z∈K,projection e z=t

lemma projection_sub (e a b:ℂ):projection e (a-b)=projection e a-projection e b:=by
  simp [projection,mul_sub,Complex.sub_re]

lemma projection_abs_le (e z:ℂ)(he:‖e‖=1):|projection e z|≤‖z‖:=by
  unfold projection
  calc
    _≤‖conj e*z‖:=Complex.abs_re_le_norm _
    _=‖z‖:=by rw [Complex.norm_mul,Complex.norm_conj,he,one_mul]

lemma root_mem_distanceLemniscate {n:ℕ}(x:Fin n→ℂ)(i:Fin n):
    x i∈distanceLemniscate x:=by
  unfold distanceLemniscate
  change (∏ j,‖x i-x j‖)≤1
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp)]
  norm_num

lemma centroid_mul_card {n:ℕ}(hn:0<n)(x:Fin n→ℂ):
    (n:ℂ)*centroid x=∑i,x i:=by
  have hnC:(n:ℂ)≠0:=by exact_mod_cast (Nat.ne_of_gt hn)
  unfold centroid
  field_simp <;> ring

lemma projection_center_sum_zero {n:ℕ}(hn:0<n)(x:Fin n→ℂ)(e:ℂ):
    ∑i,projection e (x i-centroid x)=0:=by
  unfold projection
  change (∑i,Complex.reLm (conj e*(x i-centroid x)))=0
  rw [←map_sum,←mul_sum,Finset.sum_sub_distrib]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,centroid_mul_card hn,
    sub_self,mul_zero,map_zero]

lemma exists_direction_aligned (w:ℂ):
    ∃e:ℂ,‖e‖=1∧projection e w=‖w‖:=by
  obtain ⟨c,hc,hcw⟩:=Complex.exists_norm_eq_mul_self w
  refine ⟨conj c,by simpa only [Complex.norm_conj] using hc,?_⟩
  unfold projection
  rw [conj_conj,←hcw]
  simp

lemma nonseparable_interval {K:Set ℂ}(hK:NoSeparatingLine K)
    (e:ℂ)(he:‖e‖=1){u v:ℂ}(hu:u∈K)(hv:v∈K){t:ℝ}
    (ha:projection e u≤t)(hb:t≤projection e v):
    ∃z∈K,projection e z=t:=by
  rcases lt_or_eq_of_le ha with hlt|heq
  · rcases lt_or_eq_of_le hb with hlt'|heq'
    · exact hK e he t ⟨u,hu,hlt⟩ ⟨v,hv,hlt'⟩
    · exact ⟨v,hv,heq'.symm⟩
  · exact ⟨u,hu,heq⟩

lemma nonseparable_of_preconnected {K:Set ℂ}(hK:IsPreconnected K):
    NoSeparatingLine K:=by
  intro e he t ha hb
  obtain ⟨u,hu,hu'⟩:=ha
  obtain ⟨v,hv,hv'⟩:=hb
  have hc:Continuous (projection e):=by unfold projection;fun_prop
  have hi:=hK.intermediate_value hu hv hc.continuousOn
  exact hi ⟨hu'.le,hv'.le⟩

/-- The exact sharp degree-dependent upper bound, for arbitrary root
multiplicities and nonseparable (not necessarily connected) complex
filled unit lemniscate. -/
theorem nonseparable_centroid_power_bound {n:ℕ}(hn:0<n)(r:Fin n→ℂ)
    (hK:NoSeparatingLine (distanceLemniscate r)){z:ℂ}
    (hz:z∈distanceLemniscate r):
    ‖z-centroid r‖^n≤(2:ℝ)^(n-1):=by
  classical
  let b0:=centroid r
  obtain ⟨e,he,hez⟩:=exists_direction_aligned (z-b0)
  let x:Fin n→ℝ:=fun i=>projection e (r i-b0)
  let y:ℝ:=projection e (z-b0)
  have hy0:0≤y:=by dsimp [y];rw [hez];exact norm_nonneg _
  let F:Finset ℝ:=insert y (univ.image x)
  have hF:F.Nonempty:=⟨y,mem_insert_self _ _⟩
  let a:=F.min' hF
  let b:=F.max' hF
  have hb0:0≤b:=hy0.trans (F.le_max' y (mem_insert_self _ _))
  have hroots (i:Fin n):x i∈Set.Icc a b:=by
    have hi:x i∈F:=mem_insert_of_mem (mem_image_of_mem x (mem_univ i))
    exact ⟨F.min'_le _ hi,F.le_max' _ hi⟩
  have hab:a≤b:=F.min'_le_max' hF
  have hmean:∑i,x i=0:=projection_center_sum_zero hn r e
  have hrealize (t:ℝ)(ht:t∈F):
      ∃v∈distanceLemniscate r,projection e (v-b0)=t:=by
    rcases mem_insert.mp ht with h|h
    · exact ⟨z,hz,h.symm⟩
    · obtain ⟨i,_,rfl⟩:=mem_image.mp h
      exact ⟨r i,root_mem_distanceLemniscate r i,rfl⟩
  obtain ⟨u,hu,hu'⟩:=hrealize a (F.min'_mem hF)
  obtain ⟨v,hv,hv'⟩:=hrealize b (F.max'_mem hF)
  have hbound (t:ℝ)(ht:t∈Set.Icc a b):∏i,|t-x i|≤1:=by
    have hleft:projection e u≤t+projection e b0:=by
      rw [projection_sub] at hu'
      linarith [ht.1]
    have hright:t+projection e b0≤projection e v:=by
      rw [projection_sub] at hv'
      linarith [ht.2]
    obtain ⟨w,hw,hw'⟩:=nonseparable_interval hK e he hu hv hleft hright
    have hproj:projection e (w-b0)=t:=by rw [projection_sub,hw'];ring
    have hcmp (i:Fin n):|t-x i|≤‖w-r i‖:=by
      have hEq:t-x i=projection e (w-r i):=by
        dsimp [x]
        rw [←hproj,projection_sub,projection_sub,projection_sub]
        ring
      rw [hEq]
      exact projection_abs_le e _ he
    exact (Finset.prod_le_prod₀ (fun i _=>abs_nonneg _) (fun i _=>hcmp i)).trans hw
  have hbpow:=centered_interval_radius hn x a b hmean hab hroots hbound hb0
  have hyb:y≤b:=F.le_max' y (mem_insert_self _ _)
  rw [show ‖z-centroid r‖=y from hez.symm]
  exact (pow_le_pow_left₀ hy0 hyb n).trans hbpow

/-- Erdős's entire original radius-two assertion under nonseparability. -/
theorem erdos_1976_nonseparable_centroid {n:ℕ}(hn:0<n)(r:Fin n→ℂ)
    (hK:NoSeparatingLine (distanceLemniscate r)){z:ℂ}
    (hz:z∈distanceLemniscate r):
    ‖z-centroid r‖≤2:=by
  have h:=nonseparable_centroid_power_bound hn r hK hz
  by_contra! hh
  have hlt:(2:ℝ)^n<‖z-centroid r‖^n:=
    pow_lt_pow_left₀ hh (by norm_num) (Nat.ne_of_gt hn)
  have hle:(2:ℝ)^(n-1)≤2^n:=
    pow_le_pow_right₀ (by norm_num) (by omega)
  exact (not_lt_of_ge (h.trans hle)) hlt

#print axioms nonseparable_centroid_power_bound
#print axioms erdos_1976_nonseparable_centroid

end
end Erdos1976Centroid
