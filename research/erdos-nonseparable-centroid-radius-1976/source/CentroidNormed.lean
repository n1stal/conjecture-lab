module
public import CentroidScalarFinal
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Data.Finset.Max
@[expose] public section
noncomputable section

namespace Erdos1976Centroid
open Finset
open scoped BigOperators Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The genuine metric product sublevel, in any real normed vector space. -/
def normedLemniscate {n:ℕ}(r:Fin n→E):Set E :=
  {z | ∏ i,‖z-r i‖≤1}

def normedCentroid {n:ℕ}(r:Fin n→E):E := ((n:ℝ)⁻¹) • ∑i,r i

/-- Every continuous linear projection takes a full interval of values, equivalently
no affine hyperplane can strictly separate the set into two nonempty sides with a gap. -/
def AllProjectionsIntervals (K:Set E):Prop :=
  ∀g:E→L[ℝ]ℝ,Set.OrdConnected (g '' K)

lemma intervals_of_preconnected {K:Set E}(hK:IsPreconnected K):AllProjectionsIntervals K := by
  intro g
  exact (hK.image _ g.continuous.continuousOn).ordConnected

lemma normed_root_mem {n:ℕ}(r:Fin n→E)(i:Fin n):r i∈normedLemniscate r := by
  change (∏j,‖r i-r j‖)≤1
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp)]
  norm_num

lemma normed_centroid_smul {n:ℕ}(hn:0<n)(r:Fin n→E):
    (n:ℝ) • normedCentroid r=∑i,r i := by
  unfold normedCentroid
  rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast hn.ne'),one_smul]

lemma normed_center_sum {n:ℕ}(hn:0<n)(r:Fin n→E)(g:E→L[ℝ]ℝ):
    ∑i,g (r i-normedCentroid r)=0 := by
  rw [←map_sum,Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,←Nat.cast_smul_eq_nsmul ℝ,
    normed_centroid_smul hn,sub_self,map_zero]

lemma normed_projection_abs_le (g:E→L[ℝ]ℝ)(hg:‖g‖≤1)(w:E):|g w|≤‖w‖ := by
  rw [←Real.norm_eq_abs]
  exact (g.le_opNorm w).trans (by
    simpa using mul_le_mul_of_nonneg_right hg (norm_nonneg w))

/-- Sharp degree-dependent bound with no dimension or reflexivity assumption. -/
theorem normed_nonseparable_centroid_power_bound {n:ℕ}(hn:0<n)(r:Fin n→E)
    (hK:AllProjectionsIntervals (normedLemniscate r)){z:E}
    (hz:z∈normedLemniscate r):
    ‖z-normedCentroid r‖^n≤(2:ℝ)^(n-1) := by
  classical
  let c:=normedCentroid r
  obtain ⟨g,hg,hgz⟩ := exists_dual_vector'' ℝ (z-c)
  let x:Fin n→ℝ:=fun i=>g (r i-c)
  let y:ℝ:=g (z-c)
  have hyEq:y=‖z-c‖:=hgz
  have hy0:0≤y:=by rw [hyEq];exact norm_nonneg (z-c)
  let F:Finset ℝ:=insert y (univ.image x)
  have hF:F.Nonempty:=⟨y,mem_insert_self _ _⟩
  let a:=F.min' hF
  let b:=F.max' hF
  have hb0:0≤b:=hy0.trans (F.le_max' y (mem_insert_self _ _))
  have hroots (i:Fin n):x i∈Set.Icc a b:=by
    have hi:x i∈F:=mem_insert_of_mem (mem_image_of_mem x (mem_univ i))
    exact ⟨F.min'_le _ hi,F.le_max' _ hi⟩
  have hab:a≤b:=F.min'_le_max' hF
  have hmean:∑i,x i=0:=normed_center_sum hn r g
  have hrealize (t:ℝ)(ht:t∈F):
      ∃v∈normedLemniscate r,g (v-c)=t:=by
    rcases mem_insert.mp ht with h|h
    · exact ⟨z,hz,h.symm⟩
    · obtain ⟨i,_,rfl⟩:=mem_image.mp h
      exact ⟨r i,normed_root_mem r i,rfl⟩
  obtain ⟨u,hu,hu'⟩:=hrealize a (F.min'_mem hF)
  obtain ⟨v,hv,hv'⟩:=hrealize b (F.max'_mem hF)
  have hbound (t:ℝ)(ht:t∈Set.Icc a b):∏i,|t-x i|≤1:=by
    have hleft:g u≤t+g c:=by rw [map_sub] at hu';linarith [ht.1]
    have hright:t+g c≤g v:=by rw [map_sub] at hv';linarith [ht.2]
    have hmem:t+g c∈g '' normedLemniscate r :=
      (hK g).out ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ ⟨hleft,hright⟩
    obtain ⟨w,hw,hw'⟩:=hmem
    have hproj:g (w-c)=t:=by rw [map_sub,hw'];ring
    have hcmp(i:Fin n):|t-x i|≤‖w-r i‖:=by
      have hEq:t-x i=g (w-r i):=by dsimp [x];rw [←hproj,map_sub,map_sub,map_sub];ring
      rw [hEq]
      exact normed_projection_abs_le g hg _
    exact (Finset.prod_le_prod₀ (fun i _=>abs_nonneg _) (fun i _=>hcmp i)).trans hw
  have hbpow:=centered_interval_radius hn x a b hmean hab hroots hbound hb0
  have hyb:y≤b:=F.le_max' y (mem_insert_self _ _)
  rw [show ‖z-normedCentroid r‖=y from hgz.symm]
  exact (pow_le_pow_left₀ hy0 hyb n).trans hbpow

#print axioms normed_nonseparable_centroid_power_bound

end Erdos1976Centroid
