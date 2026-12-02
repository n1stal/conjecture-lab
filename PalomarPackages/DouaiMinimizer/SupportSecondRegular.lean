module
public import SupportSecondPair

@[expose] public section

open Matrix MeasureTheory Set Finset Filter DouaiStellar DouaiBarycentric
open scoped Topology Pointwise
namespace DouaiSharp
noncomputable def secEntry {n:ℕ} (A:Finset (Fin n→ℤ)) (u v:Fin n→ℤ) (h:(Fin n→ℤ)→ℝ):ℝ:=
  deriv (fun b=>gradEntry A u (Function.update h v b)) (h v)

set_option maxHeartbeats 500000 in
theorem hRidge_param_continuous {n:ℕ} (A:Finset (Fin (n+2)→ℤ)) (u v:Fin (n+2)→ℤ)
    (au:u∈A) (av:v∈A) (_hne:u≠v) (compact:IsCompact (bodyOn A))
    (g:(Fin (n+2)→ℝ)≃ₗ[ℝ]RC n)
    (gu:∀x,(g x).1=dotProduct (castVec u) x)
    (gv:∀x,(g x).2.1=dotProduct (castVec v) x)
    (h:(Fin (n+2)→ℤ)→ℝ) (hbounds:∀i∈A,h i∈Ioo (0:ℝ) 2)
    (htrans:∀i∈A,i≠u→i≠v→let f:=chartForm g i
        chartU f≠0 ∨ h i-chartP f*h u-chartQ f*h v≠0):
    ContinuousAt (fun q=>(volume (hRidge g A u v q)).toReal) h:=by
  classical
  obtain ⟨J,K,jc,kc,jn,hbox⟩:=hPair_common_box A u v compact g
  let I:Type:=↥((A.erase u).erase v)
  let F:=fun i:I=>chartForm g i.1
  let p:=fun i:I=>chartP (F i)
  let q:=fun i:I=>chartQ (F i)
  let U:=fun i:I=>chartU (F i)
  have imem:∀i:I,i.1∈A ∧ i.1≠u ∧ i.1≠v:=by
    intro i;have h:=i.2;change i.1∈(A.erase u).erase v at h;simp only [mem_erase] at h;tauto
  have B:∀ᶠr in 𝓝 h,∀i∈A,r i≤2:=by
    apply (eventually_all_finset _).mpr;intro i hi;exact (continuous_apply i).continuousAt.eventually_le_const (hbounds i hi).2
  have EQ:∀ᶠr in 𝓝 h,hRidge g A u v r=K∩{z|∀i:I,dotProduct (U i) z≤r i.1-p i*r u-q i*r v}:=by
    filter_upwards [B] with r hr;ext z;let x:=g.symm (r u,r v,z)
    have Hx:g x=(r u,r v,z):=g.apply_symm_apply _
    have ux:dotProduct (castVec u) x=r u:=by rw [←gu,Hx]
    have vx:dotProduct (castVec v) x=r v:=by rw [←gv,Hx]
    have fo:∀i:I,dotProduct (castVec i.1) x=p i*r u+(q i*r v+dotProduct (U i) z):=by intro i;exact chart_linear (F i) (r u,r v,z)
    constructor
    · intro hz
      have hx:x∈heightBody A r:=hz
      have hp:x∈hPair A u v r (r u) (r v):=⟨ux.le,vx.le,fun i hi _ _=>hx i hi⟩
      have mask:=(hbox r hr _ (hr u au) _ (hr v av) x hp).2.2
      rw [Hx] at mask
      refine ⟨mask,fun i=>?_⟩
      have H:=hx i.1 (imem i).1;rw [fo i] at H;change dotProduct (U i) z≤_;linarith
    · rintro ⟨_,hz⟩;change x∈heightBody A r;intro i hi
      by_cases iu:i=u
      · subst i;exact ux.le
      by_cases iv:i=v
      · subst i;exact vx.le
      let j:I:=⟨i,mem_erase.mpr ⟨iv,mem_erase.mpr ⟨iu,hi⟩⟩⟩
      have H:=hz j;change dotProduct (U j) z≤r j.1-p j*r u-q j*r v at H
      rw [show i=j.1 from rfl,fo j];linarith
  have tr:∀ᵐz:Fin n→ℝ ∂volume,∀i:I,dotProduct (U i) z≠h i.1-p i*h u-q i*h v:=by
    rw [ae_all_iff];intro i
    obtain ⟨mi,ni,vi⟩:=imem i
    rcases htrans i.1 mi ni vi with h1|h2
    · exact ae_dot_ne _ h1 _
    · by_cases h0:U i=0
      · filter_upwards [] with z;rw [h0,zero_dotProduct];exact Ne.symm h2
      · exact ae_dot_ne _ h0 _
  have con:=clipped_param_continuous (T:=((Fin (n+2)→ℤ)→ℝ)) (fun (i:I) (z:Fin n→ℝ)=>dotProduct (U i) z)
    K kc.measurableSet kc.measure_lt_top.ne (fun r i=>r i.1-p i*r u-q i*r v) h
    (fun i=>(dotProductBilin ℝ ℝ (U i)).continuous_of_finiteDimensional.measurable) tr (fun i=>((continuous_apply i.1).continuousAt.sub (continuousAt_const.mul (continuous_apply u).continuousAt)).sub (continuousAt_const.mul (continuous_apply v).continuousAt))
  apply con.congr;filter_upwards [EQ] with r hr;rw [hr]

theorem secondary_incident_neighbourhood {n:ℕ} (A:Finset (Fin (n+2)→ℤ)) (u v:Fin (n+2)→ℤ)
    (au:u∈A) (av:v∈A) (hne:u≠v) (compact:IsCompact (bodyOn A))
    (g:(Fin (n+2)→ℝ)≃ₗ[ℝ]RC n) (gu:∀x,(g x).1=dotProduct (castVec u) x)
    (gv:∀x,(g x).2.1=dotProduct (castVec v) x)
    (c:ℝ) (cp:0<c)
    (jac:∀T:Set (RC n),MeasurableSet T→volume (g ⁻¹' T) = ENNReal.ofReal c*volume T)
    (h:(Fin (n+2)→ℤ)→ℝ) (hbounds:∀i∈A,h i∈Ioo (0:ℝ) 2)
    (htrans:∀i∈A,i≠u→i≠v→let f:=chartForm g i
        chartU f≠0 ∨ h i-chartP f*h u-chartQ f*h v≠0):
    (∀ᶠr in 𝓝 h,HasDerivAt (fun b=>gradEntry A u (Function.update r v b)) (secEntry A u v r) (r v))
    ∧ ContinuousAt (secEntry A u v) h:=by
  have B:∀ᶠr in 𝓝 h,∀i∈A,r i∈Ioo (0:ℝ) 2:=by
    apply (eventually_all_finset _).mpr;intro i hi;exact (continuous_apply i).continuousAt (Ioo_mem_nhds (hbounds i hi).1 (hbounds i hi).2)
  have TR:∀ᶠr in 𝓝 h,∀i∈A,i≠u→i≠v→let f:=chartForm g i
       chartU f≠0 ∨ r i-chartP f*r u-chartQ f*r v≠0:=by
    apply (eventually_all_finset _).mpr;intro i hi
    by_cases iu:i=u
    · exact Eventually.of_forall (fun _ z=>(z iu).elim)
    by_cases iv:i=v
    · exact Eventually.of_forall (fun _ _ z=>(z iv).elim)
    rcases htrans i hi iu iv with H|H
    · exact Eventually.of_forall (fun _ _ _=>Or.inl H)
    · have C:ContinuousAt (fun r:(Fin (n+2)→ℤ)→ℝ=>r i-chartP (chartForm g i)*r u-chartQ (chartForm g i)*r v) h:=by fun_prop
      filter_upwards [C.eventually_ne H] with r hr;exact fun _ _=>Or.inr hr
  have both:∀ᶠr in 𝓝 h,HasDerivAt (fun b=>gradEntry A u (Function.update r v b)) (c*(volume (hRidge g A u v r)).toReal) (r v):=by
    filter_upwards [B,TR] with r br tr;exact hPair_secondary A u v au av hne compact g gu gv c cp jac r br tr
  constructor
  · filter_upwards [both] with r hr;exact hr.congr_deriv hr.deriv.symm
  · have C:=(continuousAt_const (y:=c)).mul (hRidge_param_continuous A u v au av hne compact g gu gv h hbounds htrans)
    apply C.congr;filter_upwards [both] with r hr;exact hr.deriv.symm

theorem change_disjoint_section {n:ℕ} (P:ReflexiveHV (Fin (n+1))) (A:Finset (Fin (n+1)→ℤ))
    (same:bodyOn A=bodyOn P.normals) (u v:Fin (n+1)→ℤ) (au:u∈P.normals) (av:v∈P.normals)
    (hne:u≠v) (hno:¬∃w∈P.vertices,dotProduct u w=1 ∧ dotProduct v w=1)
    (g:(Fin (n+1)→ℝ)≃ₗ[ℝ]ℝ×(Fin n→ℝ)) (gu:∀x,(g x).1=dotProduct (castVec u) x)
    (h:(Fin (n+1)→ℤ)→ℝ) (hh:∀i∈A,h i≤5/4) (hu:3/4≤h u) (hv:3/4≤h v)
    (b:ℝ) (hb:b∈Icc (3/4:ℝ) (5/4)):
    facetSection g A u (Function.update h v b)=facetSection g A u h:=by
  classical
  ext z;let x:=g.symm (h u,z)
  have ux:dotProduct (castVec u) x=h u:=by rw [←gu];exact congrArg Prod.fst (g.apply_symm_apply _)
  have hmid:∀r:(Fin (n+1)→ℤ)→ℝ,(∀i∈A,r i≤5/4)→x∈heightBody A r→dotProduct (castVec v) x<3/4:=by
    intro r hr hx;by_contra! hV
    exact separated_facet_slabs P A same au av hno (fun i hi=>(hx i hi).trans (hr i hi)) ⟨ux.ge.trans' hu,hV⟩
  have hh':∀i∈A,Function.update h v b i≤5/4:=by
    intro i hi;by_cases eq:i=v
    · simpa [eq] using hb.2
    · simpa [Function.update_of_ne eq] using hh i hi
  unfold facetSection; simp only [Function.update_of_ne hne,mem_ofPred_eq]
  change x∈heightBody A (Function.update h v b) ↔ x∈heightBody A h
  constructor
  · intro hx i hi;by_cases eq:i=v
    · simpa [eq] using (hmid _ hh' hx).le.trans hv
    · simpa [Function.update_of_ne eq] using hx i hi
  · intro hx i hi;by_cases eq:i=v
    · simpa [eq] using (hmid _ hh hx).le.trans hb.1
    · simpa [Function.update_of_ne eq] using hx i hi

theorem secondary_disjoint_neighbourhood {n:ℕ} (P:ReflexiveHV (Fin (n+1))) (A:Finset (Fin (n+1)→ℤ))
    (sub:A⊆P.normals) (same:bodyOn A=bodyOn P.normals) (u v:Fin (n+1)→ℤ) (au:u∈A) (av:v∈A)
    (hne:u≠v) (hno:¬∃w∈P.vertices,dotProduct u w=1 ∧ dotProduct v w=1)
    (g:(Fin (n+1)→ℝ)≃ₗ[ℝ]ℝ×(Fin n→ℝ)) (gu:∀x,(g x).1=dotProduct (castVec u) x)
    (jac:MeasurePreserving g volume volume) :
    ∀ᶠr in 𝓝 (fun _:Fin (n+1)→ℤ=>(1:ℝ)),HasDerivAt (fun b=>gradEntry A u (Function.update r v b)) 0 (r v):=by
  let h:(Fin (n+1)→ℤ)→ℝ:=fun _=>1
  have good:∀ᶠr in 𝓝 h,(∀i∈A,r i∈Ioo (3/4:ℝ) (5/4)) ∧ gradEntry A u r=(volume (facetSection g A u r)).toReal:=by
    have B:∀ᶠr in 𝓝 h,∀i∈A,r i∈Ioo (3/4:ℝ) (5/4):=by
      apply (eventually_all_finset _).mpr;intro i _
      exact (continuous_apply i).continuousAt (Ioo_mem_nhds (by norm_num [h]) (by norm_num [h]))
    filter_upwards [B,facet_regular_eventually u g h A (fun i _ ni=>facet_slice_reg u i ni g gu)] with r hr rs
    have bounds:∀i∈A,r i<2:=fun i hi=>(hr i hi).2.trans (by norm_num)
    exact ⟨hr,(first_actual A u au (same ▸ hv_compact P) r (fun i hi=>(bounds i hi).le) (bounds u au) g gu jac rs).deriv⟩
  obtain ⟨O,ho,hop,hm⟩:=eventually_nhds_iff.mp good
  filter_upwards [hop.mem_nhds hm] with r hr
  have bnd:=(ho r hr).1
  have ev:∀ᶠb in 𝓝 (r v),Function.update r v b∈O:=by
    have c:Continuous (fun b:ℝ=>Function.update r v b):=continuous_const.update _ continuous_id
    apply c.continuousAt;simpa using hop.mem_nhds hr
  have eq:(fun b=>gradEntry A u (Function.update r v b))=ᶠ[𝓝 (r v)] fun _=>gradEntry A u r:=by
    filter_upwards [ev] with b hb
    rw [(ho _ hb).2,(ho r hr).2,change_disjoint_section P A same u v (sub au) (sub av) hne hno g gu r
      (fun i hi=>(bnd i hi).2.le) (bnd u au).1.le (bnd v av).1.le b]
    have H: b∈Ioo (3/4:ℝ) (5/4):=by simpa using (ho _ hb).1 v av
    exact ⟨H.1.le,H.2.le⟩
  exact (hasDerivAt_const _ _).congr_of_eventuallyEq eq
end DouaiSharp
#print axioms DouaiSharp.secondary_disjoint_neighbourhood
#print axioms DouaiSharp.secondary_incident_neighbourhood
