module
public import SupportActual

@[expose] public section

open Matrix MeasureTheory Set Finset Filter DouaiStellar DouaiBarycentric
open scoped Topology Pointwise
namespace DouaiSharp
/-- The measured one-facet chart and its full affine tangent lattice. -/
theorem exists_facet_unimodular_chart {n:ℕ} (u w:Fin (n+1)→ℤ) (hu:dotProduct u w=1) :
    ∃e:(Fin (n+1)→ℤ)≃ₗ[ℤ]ℤ×(Fin n→ℤ),∀x,(e x).1=dotProduct u x:=by
  let f:=dotProductBilin ℤ ℤ u
  let s:=LinearMap.toSpanSingleton ℤ _ w
  have hs:∀b:ℤ,f (s b)=b:=by intro b;change dotProduct u (b • w)=b;rw [dotProduct_smul,hu,smul_eq_mul,mul_one]
  let e:=splitKerEquiv f s hs
  have rank:=e.finrank_eq
  simp only [Module.finrank_pi,Fintype.card_fin,Module.finrank_prod,Module.finrank_self] at rank
  have hr:Module.finrank ℤ (LinearMap.ker f)=n:=by omega
  let c:=(Module.finBasisOfFinrankEq ℤ (LinearMap.ker f) hr).equivFun
  exact ⟨e.trans ((LinearEquiv.refl ℤ ℤ).prodCongr c),fun _=>rfl⟩
noncomputable def facetChart {n:ℕ} (e:(Fin (n+1)→ℤ)≃ₗ[ℤ]ℤ×(Fin n→ℤ)):
    (Fin (n+1)→ℝ)≃ₗ[ℝ]ℝ×(Fin n→ℝ):=(realExtendEquiv (e.trans (headEquiv ℤ n).symm)).trans (headEquiv ℝ n)
theorem facetChart_preserving {n:ℕ} (e:(Fin (n+1)→ℤ)≃ₗ[ℤ]ℤ×(Fin n→ℤ)):
    MeasurePreserving (facetChart e) volume volume:=(headPreserving n).comp (realExtend_preserving _)
theorem facetChart_height {n:ℕ} (u:Fin (n+1)→ℤ) (e:(Fin (n+1)→ℤ)≃ₗ[ℤ]ℤ×(Fin n→ℤ))
    (hf:∀x,(e x).1=dotProduct u x):∀x,(facetChart e x).1=dotProduct (castVec u) x:=by
  let a:=(LinearMap.fst ℝ ℝ (Fin n→ℝ)).comp (facetChart e).toLinearMap
  have H:a=dotProductBilin ℝ ℝ (castVec u):=by
    apply real_map_ext_lattice;intro x
    change (headEquiv ℝ n (realExtend _ _)).1=∑i,(u i:ℝ)*(x i:ℝ)
    rw [realExtend_cast];change (((e x).1:ℤ):ℝ)=_
    exact_mod_cast hf x
  intro x;exact congrFun (congrArg DFunLike.coe H) x

noncomputable def facetP {n:ℕ} (f:(ℝ×(Fin n→ℝ))→ₗ[ℝ]ℝ):ℝ:=f (1,0)
noncomputable def facetU {n:ℕ} (f:(ℝ×(Fin n→ℝ))→ₗ[ℝ]ℝ):Fin n→ℝ:=fun i=>f (0,Pi.single i 1)
theorem facet_form {n:ℕ} (f:(ℝ×(Fin n→ℝ))→ₗ[ℝ]ℝ) (x:ℝ×(Fin n→ℝ)):
    f x=facetP f*x.1+dotProduct (facetU f) x.2:=by
  let g:=LinearMap.inr ℝ ℝ (Fin n→ℝ)
  have e:f.comp g=dotProductBilin ℝ ℝ (facetU f):=by
    apply (Pi.basisFun ℝ (Fin n)).ext
    intro k;rw [Pi.basisFun_apply];change facetU f k = dotProduct _ (Pi.single k 1)
    rw [dotProduct_single_one]
  have dec:x=x.1 • (1,0)+g x.2:=by ext <;> simp [g]
  have H:=congrArg f dec;rw [map_add,map_smul,smul_eq_mul] at H
  have he:=congrArg (fun F:(Fin n→ℝ)→ₗ[ℝ]ℝ=>F x.2) e
  change f (g x.2)=dotProduct (facetU f) x.2 at he;rw [he] at H
  simpa [facetP,mul_comm (f (1,0))] using H

def heightBody {n:ℕ} (A:Finset (Fin n→ℤ)) (h:(Fin n→ℤ)→ℝ):Set (Fin n→ℝ):=
  {x|∀i∈A,dotProduct (castVec i) x≤h i}
theorem heightBody_double {n:ℕ} (A:Finset (Fin n→ℤ)) {h:(Fin n→ℤ)→ℝ} (hh:∀i∈A,h i≤2):
    heightBody A h⊆(2:ℝ) • bodyOn A:=by
  rintro x hx
  refine ⟨(2:ℝ)⁻¹ • x,?_,by simp [smul_smul]⟩;intro i hi
  rw [dotProduct_smul,smul_eq_mul];linarith [hx i hi,hh i hi]
noncomputable def facetSection {n:ℕ} (g:(Fin (n+1)→ℝ)≃ₗ[ℝ]ℝ×(Fin n→ℝ))
    (A:Finset (Fin (n+1)→ℤ)) (u:Fin (n+1)→ℤ) (h:(Fin (n+1)→ℤ)→ℝ):Set (Fin n→ℝ):=
  {z|g.symm (h u,z)∈heightBody A h}

/-- Any base support with no other parallel facet on this cut admits the
usual area-as-gradient formula, at the exact Lebesgue normalization. -/
theorem first_actual {n:ℕ} (A:Finset (Fin (n+1)→ℤ)) (u:Fin (n+1)→ℤ) (au:u∈A)
    (compact:IsCompact (bodyOn A)) (h:(Fin (n+1)→ℤ)→ℝ) (hb:∀i∈A,h i≤2) (hu:h u<2)
    (g:(Fin (n+1)→ℝ)≃ₗ[ℝ]ℝ×(Fin n→ℝ)) (gu:∀x,(g x).1=dotProduct (castVec u) x)
    (jac:MeasurePreserving g volume volume)
    (reg:∀i∈A,i≠u→let f:=(dotProductBilin ℝ ℝ (castVec i)).comp g.symm.toLinearMap
            facetU f≠0 ∨ h i-facetP f*h u≠0):
    HasDerivAt (fun a=>(volume (heightBody A (Function.update h u a))).toReal)
      (volume (facetSection g A u h)).toReal (h u):=by
  classical
  let I:Type:=↥(A.erase u)
  let F:=fun i:I=>(dotProductBilin ℝ ℝ (castVec i.1)).comp g.symm.toLinearMap
  let p:=fun i:I=>facetP (F i)
  let U:=fun i:I=>facetU (F i)
  have form:∀i:I,∀x:Fin (n+1)→ℝ,dotProduct (castVec i.1) x=p i*(g x).1+dotProduct (U i) (g x).2:=by
    intro i x;have H:=facet_form (F i) (g x)
    change dotProduct (castVec i.1) (g.symm (g x))=_ at H;rwa [g.symm_apply_apply] at H
  let C:=g '' ((2:ℝ) • bodyOn A)
  have cc:IsCompact C:=(compact.image (continuous_const_smul (2:ℝ))).image g.toLinearMap.continuous_of_finiteDimensional
  let J:=(Prod.fst '' C)∪Icc (h u-1) (h u+1)
  let K:=Prod.snd '' C
  have jc:IsCompact J:=(cc.image continuous_fst).union isCompact_Icc
  have kc:IsCompact K:=cc.image continuous_snd
  have jn:J∈𝓝 (h u):=mem_of_superset (Icc_mem_nhds (by linarith: h u-1<h u) (by linarith: h u<h u+1)) subset_union_right
  have box:∀a≤(2:ℝ),∀x∈heightBody A (Function.update h u a),(g x).1∈J ∧ (g x).2∈K:=by
    intro a ha x hx
    have bounds:∀i∈A,Function.update h u a i≤2:=by
      intro i hi;by_cases eq:i=u
      · simpa [eq] using ha
      · simpa [Function.update_of_ne eq] using hb i hi
    have H:g x∈C:=⟨x,heightBody_double A bounds hx,rfl⟩
    exact ⟨Or.inl ⟨_,H,rfl⟩,⟨_,H,rfl⟩⟩
  let S:=(J×ˢK)∩{r:ℝ×(Fin n→ℝ)|∀i:I,dotProduct (U i) r.2≤h i.1-p i*r.1}
  have Tmeas:∀a:ℝ,MeasurableSet (S∩(Prod.fst ⁻¹' Iic a)):=by
    intro a;apply MeasurableSet.inter _ (measurable_fst measurableSet_Iic)
    apply MeasurableSet.inter (jc.measurableSet.prod kc.measurableSet)
    rw [show {r:ℝ×(Fin n→ℝ)|∀i:I,dotProduct (U i) r.2≤h i.1-p i*r.1} =
      ⋂i:I,{r|dotProduct (U i) r.2≤h i.1-p i*r.1} by ext;simp]
    apply MeasurableSet.iInter;intro i;exact measurableSet_le (by unfold dotProduct;fun_prop) (by fun_prop)
  have eq:∀a≤(2:ℝ),heightBody A (Function.update h u a)=g ⁻¹' (S∩(Prod.fst ⁻¹' Iic a)):=by
    intro a ha;ext x;change _ ↔ ((_∧_)∧_)
    constructor
    · intro hx;refine ⟨⟨box a ha x hx,?_⟩,?_⟩
      · intro i;obtain ⟨neq,mem⟩:=mem_erase.mp i.2
        have b:=hx i.1 mem;rw [Function.update_of_ne neq,form] at b;linarith
      · change (g x).1≤a;rw [gu];simpa using hx u au
    · rintro ⟨⟨_,H⟩,hxu⟩ i hi
      by_cases he:i=u
      · subst i;simpa [←gu] using hxu
      · let j:I:=⟨i,mem_erase.mpr ⟨he,hi⟩⟩
        have b:=H j
        rw [Function.update_of_ne he];rw [show dotProduct (castVec i) x=_ from form j x]
        change dotProduct (U j) (g x).2≤h i - p j*(g x).1 at b;linarith
  have eqV:(fun a=>(volume (heightBody A (Function.update h u a))).toReal)=ᶠ[𝓝 (h u)] cutVolume S:=by
    filter_upwards [ge_mem_nhds hu] with a ha
    rw [eq a ha,jac.measure_preimage (Tmeas a).nullMeasurableSet];rfl
  have tran:∀ᵐz:Fin n→ℝ ∂volume,∀i:I,dotProduct (U i) z≠h i.1-p i*h u:=by
    rw [ae_all_iff];intro i
    obtain ⟨ni,mi⟩:=mem_erase.mp i.2
    rcases reg i.1 mi ni with h1|h2
    · exact ae_dot_ne _ h1 _
    · by_cases h0:U i=0
      · filter_upwards [] with z;rw [h0,zero_dotProduct];exact Ne.symm h2
      · exact ae_dot_ne _ h0 _
  have split:=moving_level_derivative (fun (i:I) (z:Fin n→ℝ)=>dotProduct (U i) z)
    K kc.measurableSet kc.measure_lt_top.ne (fun l i=>h i.1-p i*l) (h u) J jc.measurableSet
    jc.measure_lt_top.ne jn (fun i=>by unfold dotProduct;fun_prop) tran (fun i=>by fun_prop)
  have sec:K∩{z:Fin n→ℝ|∀i:I,dotProduct (U i) z≤h i.1-p i*h u}=facetSection g A u h:=by
    ext z
    let x:=g.symm (h u,z)
    have gx:g x=(h u,z):=g.apply_symm_apply _
    have selfu:dotProduct (castVec u) x=h u:=by rw [←gu,gx]
    have oth:∀i:I,dotProduct (castVec i.1) x=p i*h u+dotProduct (U i) z:=by intro i;rw [form,gx]
    change (_∧_) ↔ x∈heightBody A h
    constructor
    · rintro ⟨_,hi⟩ j hj;by_cases he:j=u
      · simpa [he] using selfu.le
      · let i:I:=⟨j,mem_erase.mpr ⟨he,hj⟩⟩
        have b:=hi i;change dotProduct (U i) z≤h j-p i*h u at b
        rw [show dotProduct (castVec j) x=_ from oth i];linarith
    · intro hx
      have hh:Function.update h u (h u)=h:=Function.update_eq_self _ _
      have bx:=box (h u) hu.le x (by rw [hh];exact hx);rw [gx] at bx
      refine ⟨bx.2,?_⟩;intro i;have b:=hx i.1 (mem_erase.mp i.2).2;rw [oth] at b;linarith
  rw [←sec];exact split.congr_of_eventuallyEq eqV
theorem clipped_param_continuous {T E I:Type*} [TopologicalSpace T] [FirstCountableTopology T] [MeasureSpace E] [Fintype I] (v:I→E→ℝ)
    (K:Set E) (hK:MeasurableSet K) (hV:volume K ≠ ⊤)
    (h:T→I→ℝ) (b:T) (hv:∀i,Measurable (v i))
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



theorem facet_slice_reg {n:ℕ} (u i:Fin (n+1)→ℤ) (ne:i≠u)
    (g:(Fin (n+1)→ℝ)≃ₗ[ℝ]ℝ×(Fin n→ℝ)) (gu:∀x,(g x).1=dotProduct (castVec u) x):
    let f:=(dotProductBilin ℝ ℝ (castVec i)).comp g.symm.toLinearMap
    facetU f≠0 ∨ (1:ℝ)-facetP f*1≠0:=by
  intro f;by_contra! h
  obtain ⟨zero,eq⟩:=h;have p:facetP f=1:=by linarith
  apply ne;ext k
  let e:Fin (n+1)→ℝ:=Pi.single k 1
  have H:=facet_form f (g e)
  change dotProduct (castVec i) (g.symm (g e))=_ at H
  rw [g.symm_apply_apply,gu,zero,zero_dotProduct,p,one_mul,add_zero] at H
  simp only [e,dotProduct_single_one] at H;change (i k:ℝ)=(u k:ℝ) at H;exact_mod_cast H

theorem facet_slice_height {n:ℕ} (g:(Fin (n+1)→ℝ)≃ₗ[ℝ]ℝ×(Fin n→ℝ))
    (u:Fin (n+1)→ℤ) (gu:∀x,(g x).1=dotProduct (castVec u) x)
    (A:Finset (Fin (n+1)→ℤ)) (h:(Fin (n+1)→ℤ)→ℝ):
    facetSection g A u h={z|∀i:↥(A.erase u),
      let f:=(dotProductBilin ℝ ℝ (castVec i.1)).comp g.symm.toLinearMap
      dotProduct (facetU f) z≤h i.1-facetP f*h u}:=by
  classical
  ext z;let x:=g.symm (h u,z)
  have xu:dotProduct (castVec u) x=h u:=by rw [←gu];exact congrArg Prod.fst (g.apply_symm_apply _)
  have form:∀i:Fin (n+1)→ℤ,let f:=(dotProductBilin ℝ ℝ (castVec i)).comp g.symm.toLinearMap
      dotProduct (castVec i) x=facetP f*h u+dotProduct (facetU f) z:=by intro i;exact facet_form ((dotProductBilin ℝ ℝ (castVec i)).comp g.symm.toLinearMap) (h u,z)
  change x∈heightBody A h ↔ _
  constructor
  · intro hx i;have H:=hx i.1 (mem_erase.mp i.2).2;rw [form] at H;dsimp only at *;linarith
  · intro H i hi;by_cases eq:i=u
    · simpa [eq] using xu.le
    · let j:↥(A.erase u):=⟨i,mem_erase.mpr ⟨eq,hi⟩⟩;have b:=H j
      dsimp only [j] at b;rw [form];linarith
theorem facet_section_continuous {T:Type*} [TopologicalSpace T] [FirstCountableTopology T] {n:ℕ}
    (A:Finset (Fin (n+1)→ℤ)) (u:Fin (n+1)→ℤ) (compact:IsCompact (bodyOn A))
    (g:(Fin (n+1)→ℝ)≃ₗ[ℝ]ℝ×(Fin n→ℝ)) (gu:∀x,(g x).1=dotProduct (castVec u) x)
    (h:T→(Fin (n+1)→ℤ)→ℝ) (b:T)
    (hb:∀ᶠt in 𝓝 b,∀i∈A,h t i≤2)
    (reg:∀i∈A,i≠u→let f:=(dotProductBilin ℝ ℝ (castVec i)).comp g.symm.toLinearMap
       facetU f≠0 ∨ h b i-facetP f*h b u≠0)
    (hc:∀i,ContinuousAt (fun t=>h t i) b):
    ContinuousAt (fun t=>(volume (facetSection g A u (h t))).toReal) b:=by
  classical
  let I:Type:=↥(A.erase u)
  let F:=fun i:I=>(dotProductBilin ℝ ℝ (castVec i.1)).comp g.symm.toLinearMap
  let p:=fun i:I=>facetP (F i)
  let U:=fun i:I=>facetU (F i)
  let K:=Prod.snd '' (g '' ((2:ℝ) • bodyOn A))
  have kc:IsCompact K:=((compact.image (continuous_const_smul (2:ℝ))).image g.toLinearMap.continuous_of_finiteDimensional).image continuous_snd
  have B:∀ᶠt in 𝓝 b,facetSection g A u (h t) = K ∩ {z|∀i:I,dotProduct (U i) z≤h t i.1-p i*h t u}:=by
    filter_upwards [hb] with t ht
    have hsub:facetSection g A u (h t)⊆K:=by
      intro z hz
      have mem:=heightBody_double A ht hz
      refine ⟨(h t u,z),⟨g.symm (h t u,z),mem,g.apply_symm_apply _⟩,rfl⟩
    rw [←facet_slice_height g u gu];exact (inter_eq_right.mpr hsub).symm
  have tr:∀ᵐz:Fin n→ℝ ∂volume,∀i:I,dotProduct (U i) z≠h b i.1-p i*h b u:=by
    rw [ae_all_iff];intro i
    obtain ⟨ni,mi⟩:=mem_erase.mp i.2
    rcases reg i.1 mi ni with h1|h2
    · exact ae_dot_ne _ h1 _
    · by_cases h0:U i=0
      · filter_upwards [] with z;rw [h0,zero_dotProduct];exact Ne.symm h2
      · exact ae_dot_ne _ h0 _
  have con:=clipped_param_continuous (fun (i:I) (z:Fin n→ℝ)=>dotProduct (U i) z)
    K kc.measurableSet kc.measure_lt_top.ne (fun t i=>h t i.1-p i*h t u) b
    (fun i=>by unfold dotProduct;fun_prop) tr (fun i=>(hc _).sub (continuousAt_const.mul (hc _)))
  apply con.congr;filter_upwards [B] with t ht;rw [ht]
end DouaiSharp
#print axioms DouaiSharp.facet_section_continuous
#print axioms DouaiSharp.first_actual
