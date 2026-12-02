module
public import SupportBM
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
namespace DouaiSharp
noncomputable def cutVolume {E:Type*} [MeasureSpace E] (S:Set (ℝ × E)) (h:ℝ) : ℝ :=
  (volume (S ∩ (Prod.fst ⁻¹' Iic h))).toReal
noncomputable def cutArea {E:Type*} [MeasureSpace E] (S:Set (ℝ × E)) (h:ℝ) : ℝ :=
  (volume (Prod.mk h ⁻¹' S)).toReal
theorem cutVolume_derivative {E:Type*} [MeasureSpace E] [SFinite (volume:Measure E)] (S:Set (ℝ × E))
    (hs:MeasurableSet S) (hf:volume S≠⊤) (h:ℝ) (hc:ContinuousAt (cutArea S) h) :
    HasDerivAt (cutVolume S) (cutArea S h) h := by
  let f:=fun t:ℝ=>volume (Prod.mk t ⁻¹' S)
  have fm:Measurable f:=measurable_measure_prodMk_left hs
  have intf:(∫⁻t,f t)≠⊤:=by
    rw [Measure.volume_eq_prod ℝ E,Measure.prod_apply hs] at hf
    exact hf
  have hi:Integrable (cutArea S):=integrable_toReal_of_lintegral_ne_top fm.aemeasurable intf
  have fid: ∀z:ℝ, cutVolume S z=∫t in Iic z, cutArea S t:=by
    intro z;classical
    have hc':MeasurableSet (S∩(Prod.fst ⁻¹' Iic z)):=hs.inter (measurable_fst measurableSet_Iic)
    have iden:∀t:ℝ, volume (Prod.mk t ⁻¹' (S∩(Prod.fst ⁻¹' Iic z)))=
           (Iic z).indicator f t:=by
      intro t;by_cases ht:t≤z
      · have hh: Prod.mk t ⁻¹' (S∩(Prod.fst ⁻¹' Iic z))=Prod.mk t ⁻¹' S:=by ext x; simp [ht]
        simp [hh,f,ht]
      · have hh: Prod.mk t ⁻¹' (S∩(Prod.fst ⁻¹' Iic z))=∅:=by ext x; simp [ht]
        simp [hh,ht]
    unfold cutVolume
    rw [Measure.volume_eq_prod ℝ E,Measure.prod_apply hc',funext iden,lintegral_indicator measurableSet_Iic]
    exact (integral_toReal fm.aemeasurable.restrict ((ae_lt_top fm intf).filter_mono (ae_restrict_le))).symm
  have primitive:cutVolume S = fun z=>cutVolume S h+∫t in h..z,cutArea S t:=by
    ext z;rw [fid z,fid h,← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn];ring
  rw [primitive]
  convert (
    (hasDerivAt_const h (cutVolume S h)).add
    (intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
      fm.ennreal_toReal.stronglyMeasurable.stronglyMeasurableAtFilter hc)) using 1 <;> simp [cutArea,f,Pi.add_def]

theorem ae_dot_ne {n:ℕ} (u:Fin n→ℝ) (hu:u≠0) (c:ℝ) :
    ∀ᵐx:Fin n→ℝ ∂volume, dotProduct u x≠c := by
  let L:AffineSubspace ℝ (Fin n→ℝ):=
    {carrier:={x|dotProduct u x=c}
     smul_vsub_vadd_mem':=by
       intro t x y z hx hy hz
       change dotProduct u (t • (x-y)+z)=c
       change dotProduct u x=c at hx;change dotProduct u y=c at hy
       change dotProduct u z=c at hz
       simp [dotProduct_add,dotProduct_sub,dotProduct_smul,hx,hy,hz]}
  have hp:L≠⊤:=by
    intro ht
    have h:∀x:Fin n→ℝ,dotProduct u x=c:=by
      intro x;change x∈L;rw [ht];trivial
    have cz:c=0:=by simpa using (h 0).symm
    apply hu;ext k;simpa [cz] using h (Pi.single k 1)
  apply ae_iff.mpr
  simp only [not_not];change volume (↑L : Set (Fin n→ℝ))=0;exact Measure.addHaar_affineSubspace volume L hp


/-- Dominated convergence for a bounded intersection of varying measurable inequalities. -/
theorem clipped_level_continuous {E I:Type*} [MeasureSpace E] [Fintype I] (v:I→E→ℝ)
    (K:Set E) (hK:MeasurableSet K) (hV:volume K ≠ ⊤)
    (h:ℝ→I→ℝ) (b:ℝ) (hv:∀i,Measurable (v i))
    (hgood:∀ᵐx:E ∂volume,∀i,v i x ≠ h b i)
    (hh:∀i,ContinuousAt (fun t=>h t i) b) :
    ContinuousAt (fun t=>(volume (K∩{x|∀i,v i x≤h t i})).toReal) b := by
  classical
  let B:=fun t=>K∩{x|∀i,v i x≤h t i}
  let F:=fun t=> (B t).indicator (1:(E)→ℝ)
  have hB:∀t,MeasurableSet (B t):=by
    intro t;apply hK.inter;rw [show {x:E|∀i,v i x≤h t i}=⋂i,{x|v i x≤h t i} by ext;simp];exact MeasurableSet.iInter (fun i=>measurableSet_le (hv i) measurable_const)
  have hid:∀t,(∫x,F t x)=(volume (B t)).toReal:=fun t=>integral_indicator_one (hB t)
  change Tendsto (fun t=>(volume (B t)).toReal) (𝓝 b) (𝓝 (volume (B b)).toReal)
  simp_rw [←hid]
  apply tendsto_integral_filter_of_dominated_convergence (K.indicator (1:(E)→ℝ))
  · exact Eventually.of_forall (fun t=>(measurable_one.indicator (hB t)).aestronglyMeasurable)
  · apply Eventually.of_forall;intro t;apply Eventually.of_forall;intro x
    by_cases hb:x∈B t
    · have hk:x∈K:=hb.1;simp [F,Set.indicator_of_mem hb,Set.indicator_of_mem hk]
    · by_cases hk:x∈K <;> simp [F,Set.indicator_of_notMem hb,hk]
  · exact (integrableOn_const hV).integrable_indicator hK
  · filter_upwards [hgood] with x hx
    apply tendsto_const_nhds.congr'
    have ev:∀ᶠt in 𝓝 b,∀i,v i x≤h t i ↔ v i x≤h b i:=by
      apply eventually_all.mpr;intro i
      rcases lt_or_gt_of_ne (hx i) with hl|hr
      · filter_upwards [(hh i).eventually_const_le hl] with t ht
        simp [ht,hl.le]
      · filter_upwards [(hh i).eventually_lt_const hr] with t ht
        simp [not_le.mpr ht,not_le.mpr hr]
    filter_upwards [ev] with t ht
    have eq: x∈B t↔x∈B b:=by
      change (_∧∀i,v i x≤h t i)↔(_∧∀i,v i x≤h b i);simp_rw [ht]
    by_cases hb:x∈B b
    · simp [F,hb,eq.mpr hb]
    · have hn:x∉B t:=fun hx'=>hb (eq.mp hx');simp [F,hb,hn]


/-- Null face case, needed at nonsimple vertices. If the limiting common
slice has zero measure, its volume is continuous with no transversality at
all: almost every point strictly violates at least one inequality. -/
theorem clipped_level_continuous_null {E I:Type*} [MeasureSpace E] [Fintype I] (v:I→E→ℝ)
    (K:Set E) (hK:MeasurableSet K) (hV:volume K ≠ ⊤)
    (h:ℝ→I→ℝ) (b:ℝ) (hv:∀i,Measurable (v i))
    (hnull:volume (K∩{x|∀i,v i x≤h b i})=0)
    (hh:∀i,ContinuousAt (fun t=>h t i) b) :
    ContinuousAt (fun t=>(volume (K∩{x|∀i,v i x≤h t i})).toReal) b := by
  classical
  let B:=fun t=>K∩{x|∀i,v i x≤h t i}
  let F:=fun t=>(B t).indicator (1:E→ℝ)
  have hB:∀t,MeasurableSet (B t):=by
    intro t;apply hK.inter;rw [show {x:E|∀i,v i x≤h t i}=⋂i,{x|v i x≤h t i} by ext;simp];exact MeasurableSet.iInter (fun i=>measurableSet_le (hv i) measurable_const)
  have hid:∀t,(∫x,F t x)=(volume (B t)).toReal:=fun t=>integral_indicator_one (hB t)
  change Tendsto (fun t=>(volume (B t)).toReal) (𝓝 b) (𝓝 (volume (B b)).toReal)
  simp_rw [←hid]
  apply tendsto_integral_filter_of_dominated_convergence (K.indicator (1:E→ℝ))
  · exact Eventually.of_forall (fun t=>(measurable_one.indicator (hB t)).aestronglyMeasurable)
  · apply Eventually.of_forall; intro t;apply Eventually.of_forall;intro x
    by_cases hb:x∈B t
    · have hk:x∈K:=hb.1;simp [F,Set.indicator_of_mem hb,Set.indicator_of_mem hk]
    · by_cases hk:x∈K <;> simp [F,Set.indicator_of_notMem hb,hk]
  · exact (integrableOn_const hV).integrable_indicator hK
  · have good:∀ᵐx:E ∂volume,x∉B b:=by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hnull
    filter_upwards [good] with x hx
    apply tendsto_const_nhds.congr'
    have ev:∀ᶠt in 𝓝 b,x∉B t:=by
      by_cases hk:x∈K
      · have hvio:¬∀i,v i x≤h b i:=fun H=>hx ⟨hk,H⟩
        push Not at hvio;obtain ⟨i,hi⟩:=hvio
        filter_upwards [(hh i).eventually_lt_const hi] with t ht
        exact fun hi'=> (not_le_of_gt ht) (hi'.2 i)
      · exact Eventually.of_forall (fun t hi=>hk hi.1)
    filter_upwards [ev] with t ht;simp [F,hx,ht]
/-- Continuity of any bounded polyhedral slice under moving support heights.
Nonzero projected normals make the exceptional boundary a finite union of null
affine hyperplanes. No simplicity or moving face-lattice assumption. -/
theorem clipped_support_continuous {n:ℕ} {I:Type*} [Fintype I] (u:I→Fin n→ℝ)
    (K:Set (Fin n→ℝ)) (hK:MeasurableSet K) (hV:volume K ≠ ⊤)
    (h:ℝ→I→ℝ) (b:ℝ) (hu:∀i,u i≠0 ∨ h b i≠0) (hh:∀i,ContinuousAt (fun t=>h t i) b) :
    ContinuousAt (fun t=>(volume (K∩supportBody u (h t))).toReal) b := by
  apply clipped_level_continuous (fun i x=>dotProduct (u i) x) K hK hV h b
  · intro i;exact (show Continuous (fun x:Fin n→ℝ=>∑k,u i k*x k) by fun_prop).measurable
  · apply ae_all_iff.mpr;intro i
    by_cases hz:u i=0
    · exact Eventually.of_forall (fun x=>by simpa [hz] using ((hu i).resolve_left (not_not.mpr hz)).symm)
    · exact ae_dot_ne (u i) hz _
  · exact hh

/-- Actual moving coordinate facet in a finite chart, with arbitrarily many
other affine inequalities (a nonsimple vertex is no obstruction). -/
theorem moving_facet_volume_derivative {n:ℕ} {I:Type*} [Fintype I]
    (u:I→Fin n→ℝ) (K:Set (Fin n→ℝ)) (hK:MeasurableSet K) (hV:volume K ≠ ⊤)
    (h:ℝ→I→ℝ) (b:ℝ) (J:Set ℝ) (jm:MeasurableSet J) (jf:volume J≠⊤) (jn:J∈𝓝 b) (hu:(∀i,u i≠0 ∨ h b i≠0) ∨ volume (K∩supportBody u (h b))=0) (hh:∀i,Continuous (fun t=>h t i)) :
    let S:Set (ℝ × (Fin n→ℝ)) :=
      (J ×ˢ K) ∩ {p | p.2∈supportBody u (h p.1)}
    HasDerivAt (cutVolume S) (volume (K∩supportBody u (h b))).toReal b := by
  classical
  intro S
  have he: {p:ℝ × (Fin n→ℝ)| p.2∈supportBody u (h p.1)} =
    ⋂i,{p | dotProduct (u i) p.2 ≤ h p.1 i}:=by ext p; simp [supportBody,dotProduct]
  have Hmeas:MeasurableSet S:=by
    apply MeasurableSet.inter (jm.prod hK)
    rw [he];apply MeasurableSet.iInter;intro i
    exact measurableSet_le (show Continuous (fun p:ℝ × (Fin n→ℝ)=> ∑k,u i k*p.2 k) by fun_prop).measurable
      ((hh i).measurable.comp measurable_fst)
  have Hfin:volume S≠⊤:=by
    apply ne_top_of_le_ne_top _ (measure_mono (show S⊆J×ˢK from inter_subset_left))
    rw [Measure.volume_eq_prod ℝ (Fin n→ℝ),Measure.prod_prod]
    exact ENNReal.mul_ne_top jf hV
  have eq:∀t∈J,Prod.mk t ⁻¹' S=K∩supportBody u (h t):=by intro t ht;ext x;simp [S,ht]
  have hcut:cutArea S =ᶠ[𝓝 b] (fun t=>(volume (K∩supportBody u (h t))).toReal):=by
    filter_upwards [jn] with t ht;unfold cutArea;rw [eq t ht]
  have con:ContinuousAt (fun t=>(volume (K∩supportBody u (h t))).toReal) b:=by
    rcases hu with hu|hz
    · exact clipped_support_continuous u K hK hV h b hu (fun i=>(hh i).continuousAt)
    · apply clipped_level_continuous_null (fun i x=>dotProduct (u i) x) K hK hV h b _ hz (fun i=>(hh i).continuousAt)
      intro i;exact (show Continuous (fun x:Fin n→ℝ=>∑k,u i k*x k) by fun_prop).measurable
  have area:=hcut.eq_of_nhds
  have hd:=cutVolume_derivative S Hmeas Hfin b (con.congr hcut.symm)
  rwa [area] at hd

/-- Fubini/FTC bridge for an arbitrary bounded measurable slice with varying
inequalities. This also applies recursively to a facet chart. -/
theorem moving_level_derivative {E I:Type*} [MeasureSpace E] [SFinite (volume:Measure E)] [Fintype I]
    (v:I→E→ℝ) (K:Set E) (hK:MeasurableSet K) (hV:volume K ≠ ⊤)
    (h:ℝ→I→ℝ) (b:ℝ) (J:Set ℝ) (jm:MeasurableSet J) (jf:volume J≠⊤) (jn:J∈𝓝 b) (hv:∀i,Measurable (v i))
    (hu:∀ᵐx:E ∂volume,∀i,v i x ≠ h b i) (hh:∀i,Continuous (fun t=>h t i)) :
    let S:Set (ℝ × E) :=
      (J ×ˢ K) ∩ {p | ∀i,v i p.2≤h p.1 i}
    HasDerivAt (cutVolume S) (volume (K∩{x|∀i,v i x≤h b i})).toReal b := by
  classical
  intro S
  have he: {p:ℝ × E | ∀i,v i p.2≤h p.1 i} =
    ⋂i,{p | v i p.2 ≤ h p.1 i}:=by ext p; simp
  have Hmeas:MeasurableSet S:=by
    apply MeasurableSet.inter (jm.prod hK)
    rw [he];apply MeasurableSet.iInter;intro i
    exact measurableSet_le ((hv i).comp measurable_snd)
      ((hh i).measurable.comp measurable_fst)
  have Hfin:volume S≠⊤:=by
    apply ne_top_of_le_ne_top _ (measure_mono (show S⊆J×ˢK from inter_subset_left))
    rw [Measure.volume_eq_prod ℝ (E),Measure.prod_prod]
    exact ENNReal.mul_ne_top jf hV
  have eq:∀t∈J,Prod.mk t ⁻¹' S=K∩{x:E|∀i,v i x≤h t i}:=by intro t ht;ext x;simp [S,ht]
  have hcut:cutArea S =ᶠ[𝓝 b] (fun t=>(volume (K∩{x:E|∀i,v i x≤h t i})).toReal):=by
    filter_upwards [jn] with t ht;unfold cutArea;rw [eq t ht]
  have con:=clipped_level_continuous v K hK hV h b hv hu (fun i=>(hh i).continuousAt)
  have area:=hcut.eq_of_nhds
  have hd:=cutVolume_derivative S Hmeas Hfin b (con.congr hcut.symm)
  rwa [area] at hd

/-- Null exceptional hyperplane in a two-coordinate flag chart. -/
theorem ae_product_level {n:ℕ} (u:Fin n→ℝ) (q c:ℝ)
    (h:u≠0 ∨ q≠0 ∨ c≠0) :
    ∀ᵐx:ℝ × (Fin n→ℝ) ∂volume, q*x.1+dotProduct u x.2≠c := by
  let L:AffineSubspace ℝ (ℝ × (Fin n→ℝ)):=
    {carrier:={x|q*x.1+dotProduct u x.2=c}
     smul_vsub_vadd_mem':=by
       intro t x y z hx hy hz
       change q*(t*(x.1-y.1)+z.1)+dotProduct u (t • (x.2-y.2)+z.2)=c
       change q*x.1+dotProduct u x.2=c at hx;change q*y.1+dotProduct u y.2=c at hy
       change q*z.1+dotProduct u z.2=c at hz
       rw [dotProduct_add,dotProduct_smul,dotProduct_sub,smul_eq_mul]
       linear_combination t*hx - t*hy + hz}
  have hp:L≠⊤:=by
    intro ht
    have H:∀x:ℝ × (Fin n→ℝ),q*x.1+dotProduct u x.2=c:=by
      intro x;change x∈L;rw [ht];trivial
    have cz:c=0:=by simpa using (H (0,0)).symm
    have qz:q=0:=by simpa [cz] using H (1,0)
    have uz:u=0:=by ext k;simpa [cz] using H (0,Pi.single k 1)
    tauto
  apply ae_iff.mpr;simp only [not_not]
  let : (volume : Measure (ℝ × (Fin n→ℝ))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  change volume (↑L : Set (ℝ × (Fin n→ℝ)))=0;exact Measure.addHaar_affineSubspace volume L hp

/-- Two independent coordinate facets.  The mixed support derivative of the
actual volume in this bounded chart is the Euclidean coordinate volume of the
common ridge, including zero-volume ridges.  When the slice has positive volume, no third equality may contain the entire
plane; when it has zero volume, no such assumption is needed. The first
cut only excludes a third equality containing its whole single-cut plane. -/
theorem mixed_facet_volume_derivative {n:ℕ} {I:Type*} [Fintype I]
    (u:I→Fin n→ℝ) (p q h:I→ℝ) (K:Set (Fin n→ℝ))
    (hK:MeasurableSet K) (hV:volume K ≠ ⊤)
    (a₀ b₀:ℝ) (J:Set ℝ) (jm:MeasurableSet J) (jf:volume J≠⊤) (ja:J∈𝓝 a₀) (jb:J∈𝓝 b₀)
    (hfirst:∀i,u i≠0 ∨ q i≠0 ∨ h i-p i*a₀≠0)
    (hu:(∀i,u i≠0 ∨ h i-p i*a₀-q i*b₀≠0) ∨ volume (K∩supportBody u (fun i=>h i-p i*a₀-q i*b₀))=0) :
    let V:=fun a b:ℝ=>cutVolume ((J ×ˢ ((J∩Iic b) ×ˢ K)) ∩
       {r:ℝ × (ℝ × (Fin n→ℝ))|∀i,q i*r.2.1+dotProduct (u i) r.2.2≤h i-p i*r.1}) a
    HasDerivAt (fun b=>deriv (fun a=>V a b) a₀)
      (volume (K∩supportBody u (fun i=>h i-p i*a₀-q i*b₀))).toReal b₀ := by
  classical
  intro V
  let v:=fun (i:I) (x:ℝ × (Fin n→ℝ))=>q i*x.1+dotProduct (u i) x.2
  let S:= (J×ˢK)∩{r:ℝ × (Fin n→ℝ)| r.2∈supportBody u (fun i=>h i-p i*a₀-q i*r.1)}
  have first:∀b:ℝ,deriv (fun a=>V a b) a₀=cutVolume S b:=by
    intro b
    let K':=(J∩Iic b)×ˢK
    have mk:MeasurableSet K':=(jm.inter measurableSet_Iic).prod hK
    have fk:volume K'≠⊤:=by
      dsimp [K']; rw [Measure.volume_eq_prod ℝ (Fin n→ℝ),Measure.prod_prod]
      exact ENNReal.mul_ne_top (ne_top_of_le_ne_top jf (measure_mono inter_subset_left)) hV
    have hgood:∀ᵐx:ℝ × (Fin n→ℝ) ∂volume,∀i,v i x≠h i-p i*a₀:=by
      apply ae_all_iff.mpr;intro i
      simpa [v] using ae_product_level (u i) (q i) (h i-p i*a₀)
        (hfirst i)
    have H:= moving_level_derivative v K' mk fk (fun t i=>h i-p i*t) a₀ J jm jf ja
      (fun i=> by dsimp [v,dotProduct];fun_prop) hgood (fun i=>by fun_prop)
    dsimp only at H
    change deriv (fun a=>cutVolume _ a) a₀=_
    rw [H.deriv]; unfold cutVolume
    congr 2;ext x;change
      ((((x.1∈J ∧ x.1≤b) ∧ x.2∈K)) ∧ ∀i,v i x≤h i-p i*a₀) ↔
      (((x.1∈J ∧ x.2∈K) ∧ ∀i,dotProduct (u i) x.2≤h i-p i*a₀-q i*x.1) ∧ x.1≤b)
    simp only [v,le_sub_iff_add_le',add_comm]
    tauto
  have H:=moving_facet_volume_derivative u K hK hV (fun b i=>h i-p i*a₀-q i*b) b₀ J jm jf jb
    (by simpa using hu) (fun i=>by fun_prop)
  dsimp only at H
  rw [funext first]
  simpa [S] using H
end DouaiSharp
#print axioms DouaiSharp.mixed_facet_volume_derivative
#print axioms DouaiSharp.ae_product_level
#print axioms DouaiSharp.moving_facet_volume_derivative
#print axioms DouaiSharp.clipped_support_continuous
#print axioms DouaiSharp.cutVolume_derivative
