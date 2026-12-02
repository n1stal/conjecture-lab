module
public import SupportFirst
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Partial

@[expose] public section

open Asymptotics Filter Set Finset
open scoped Topology Convex
namespace DouaiSharp
/-- Moving one real coordinate while the other parameters move. Specialized
from A. Tucker, mathlib FDeriv.Partial, Apache-2.0. -/
theorem curve_partial {I:Type*} [DecidableEq I] (F:(I→ℝ)→ℝ) (i:I) (D:(I→ℝ)→ℝ) (x:I→ℝ)
    (df:∀ᶠq in 𝓝 x,HasDerivAt (fun z=>F (Function.update q i z)) (D q) (q i))
    (dc:ContinuousAt D x) (q:ℝ→I→ℝ) (t₀:ℝ) (qt:Tendsto q (𝓝 t₀) (𝓝 x))
    (a b:ℝ→ℝ) (ha:Tendsto a (𝓝 t₀) (𝓝 (x i))) (hb:Tendsto b (𝓝 t₀) (𝓝 (x i))) :
    (fun t=>F (Function.update (q t) i (a t))-F (Function.update (q t) i (b t))-
       (a t-b t)*D x)=o[𝓝 t₀](fun t=>a t-b t):=by
  let G:=fun (t:ℝ) (z:ℝ)=>F (Function.update (q t) i z)
  let d:=fun (t z:ℝ)=>D (Function.update (q t) i z)
  have he:Tendsto (fun v:ℝ×ℝ=>Function.update (q v.1) i v.2) (𝓝 t₀ ×ˢ 𝓝 (x i)) (𝓝 x):=by
    simpa using (qt.comp tendsto_fst).update i (tendsto_snd (f:=𝓝 t₀) (g:=𝓝 (x i)))
  have hd:∀ᶠv:ℝ×ℝ in 𝓝 t₀ ×ˢ 𝓝 (x i),HasDerivAt (G v.1) (d v.1 v.2) v.2:=by
    filter_upwards [he.eventually df] with v hv;simpa [G,d,Function.update_idem] using hv
  have hc:Tendsto (Function.uncurry d) (𝓝 t₀ ×ˢ 𝓝 (x i)) (𝓝 (D x)):=dc.tendsto.comp he
  rw [isLittleO_iff];intro ε hε
  have hd':∀ᶠt in 𝓝 t₀,∀z∈[b t -[ℝ] a t],HasDerivAt (G t) (d t z) z:=by
    have H:∀ᶠv:ℝ×ℝ in 𝓝 t₀ ×ˢ 𝓝[Set.univ] (x i),HasDerivAt (G v.1) (d v.1 v.2) v.2:=by simpa using hd
    exact H.segment_of_prod_nhdsWithin hb ha (by simp)
  have hc':∀ᶠt in 𝓝 t₀,∀z∈[b t -[ℝ] a t],‖d t z - D x‖<ε:=by
    have H:∀ᶠv:ℝ×ℝ in 𝓝 t₀ ×ˢ 𝓝[Set.univ] (x i),‖d v.1 v.2-D x‖<ε:=by
      simpa [dist_eq_norm_sub,Function.uncurry] using (Metric.tendsto_nhds.mp hc ε hε)
    exact H.segment_of_prod_nhdsWithin hb ha (by simp)
  filter_upwards [hd',hc'] with t ht heps
  let seg:=[b t -[ℝ] a t]
  have H:=Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f:=G t)
    (φ:=ContinuousLinearMap.toSpanSingleton ℝ (D x))
    (fun z (hz:z∈seg)=>(ht z hz).hasFDerivAt.hasFDerivWithinAt)
    (fun z (hz:z∈seg)=>show ‖ContinuousLinearMap.toSpanSingleton ℝ (d t z)-ContinuousLinearMap.toSpanSingleton ℝ (D x)‖≤ε from by
      have eq:ContinuousLinearMap.toSpanSingleton ℝ (d t z)-ContinuousLinearMap.toSpanSingleton ℝ (D x)=ContinuousLinearMap.toSpanSingleton ℝ (d t z-D x):=by ext;simp
      rw [eq,ContinuousLinearMap.norm_toSpanSingleton];exact (heps z hz).le)
    (convex_segment ..) (left_mem_segment ..) (right_mem_segment ..)
  simpa [G,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul] using H

/-- Coordinate telescoping for continuous partial derivatives. Works for a
finite set in an infinite parameter space without a smoothness assumption. -/
theorem line_derivative_finset {I:Type*} [DecidableEq I] (F:(I→ℝ)→ℝ) (S:Finset I)
    (D:I→(I→ℝ)→ℝ) (x y:I→ℝ)
    (df:∀i∈S,∀ᶠq in 𝓝 x,HasDerivAt (fun z=>F (Function.update q i z)) (D i q) (q i))
    (dc:∀i∈S,ContinuousAt (D i) x) :
    HasDerivAt (fun t=>F (fun j=>if j∈S then x j+t*y j else x j))
     (∑i∈S,y i * D i x) 0:=by
  induction S using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const (0:ℝ) (F x))
  | @insert i S ni ih =>
    let q:=fun (t:ℝ) j=>if j∈S then x j+t*y j else x j
    have q0:q 0=x:=by funext j;by_cases m:j∈S <;> simp [q,m]
    have qt:Tendsto q (𝓝 0) (𝓝 x):=by
      rw [tendsto_pi_nhds];intro j;by_cases m:j∈S
      · simpa [q,m] using (show ContinuousAt (fun t:ℝ=>x j+t*y j) 0 by fun_prop).tendsto
      · simpa [q,m] using (tendsto_const_nhds: Tendsto (fun _:ℝ=>x j) (𝓝 0) (𝓝 (x j)))
    have ai:Tendsto (fun t:ℝ=>x i+t*y i) (𝓝 0) (𝓝 (x i)):=by
      simpa using (show ContinuousAt (fun t:ℝ=>x i+t*y i) 0 by fun_prop).tendsto
    have est:=curve_partial F i (D i) x (df i (mem_insert_self ..)) (dc i (mem_insert_self ..))
      q 0 qt (fun t=>x i+t*y i) (fun _=>x i) ai tendsto_const_nhds
    have est':=est.trans_isBigO (show (fun t:ℝ=>x i+t*y i-x i)=O[𝓝 0](fun t:ℝ=>t-0) from by
      simpa [mul_comm (y i)] using isBigO_const_mul_self (y i) (fun t:ℝ=>t-0) (𝓝 0))
    have IH:=ih (fun j hj=>df j (mem_insert_of_mem hj)) (fun j hj=>dc j (mem_insert_of_mem hj))
    have E:=est'.add IH.isLittleO
    rw [hasDerivAt_iff_isLittleO]
    apply E.congr' _ (EventuallyEq.refl ..)
    apply Eventually.of_forall;intro t
    have upd:Function.update (q t) i (x i+t*y i)=
        (fun j=>if j∈insert i S then x j+t*y j else x j):=by
      funext j;by_cases eq:j=i
      · simp [eq]
      · simp [q,eq]
    have idu:Function.update (q t) i (x i)=q t:=by
      have ei:q t i=x i:=by simp [q,ni]
      rw [←ei,Function.update_eq_self]
    have both:(fun j=>if j∈insert i S then x j+0*y j else x j)=x:=by funext j;simp
    change _+_=_
    rw [upd,idu,sum_insert ni,both]
    simp only [q,zero_mul,add_zero,ite_self,sub_zero,smul_eq_mul]
    ring

open Matrix MeasureTheory DouaiBarycentric DouaiStellar
open scoped Pointwise
noncomputable def HVolume {n:ℕ} (A:Finset (Fin n→ℤ)) (h:(Fin n→ℤ)→ℝ):ℝ:=(volume (heightBody A h)).toReal
noncomputable def gradEntry {n:ℕ} (A:Finset (Fin n→ℤ)) (i:Fin n→ℤ) (h:(Fin n→ℤ)→ℝ):ℝ:=
  deriv (fun z=>HVolume A (Function.update h i z)) (h i)
theorem facet_regular_eventually {n:ℕ} (u:Fin (n+1)→ℤ) (g:(Fin (n+1)→ℝ)≃ₗ[ℝ]ℝ×(Fin n→ℝ))
    (h:(Fin (n+1)→ℤ)→ℝ) (A:Finset (Fin (n+1)→ℤ))
    (reg:∀i∈A,i≠u→let f:=(dotProductBilin ℝ ℝ (castVec i)).comp g.symm.toLinearMap
       facetU f≠0 ∨ h i-facetP f*h u≠0):
    ∀ᶠq in 𝓝 h,∀i∈A,i≠u→let f:=(dotProductBilin ℝ ℝ (castVec i)).comp g.symm.toLinearMap
       facetU f≠0 ∨ q i-facetP f*q u≠0:=by
  apply (eventually_all_finset _).mpr;intro i hi
  by_cases eq:i=u
  · exact Eventually.of_forall (fun _ z=>(z eq).elim)
  let f:=(dotProductBilin ℝ ℝ (castVec i)).comp g.symm.toLinearMap
  rcases reg i hi eq with H|H
  · exact Eventually.of_forall (fun _ _=>Or.inl H)
  · have c:ContinuousAt (fun q:(Fin (n+1)→ℤ)→ℝ=>q i-facetP f*q u) h:=by fun_prop
    filter_upwards [c.eventually_ne H] with q hq;exact fun _=>Or.inr hq
theorem grad_reg_neighbourhood {n:ℕ} (A:Finset (Fin (n+1)→ℤ)) (u:Fin (n+1)→ℤ) (au:u∈A)
    (compact:IsCompact (bodyOn A)) (h:(Fin (n+1)→ℤ)→ℝ) (hb:∀i∈A,h i<2)
    (g:(Fin (n+1)→ℝ)≃ₗ[ℝ]ℝ×(Fin n→ℝ)) (gu:∀x,(g x).1=dotProduct (castVec u) x)
    (jac:MeasurePreserving g volume volume)
    (reg:∀i∈A,i≠u→let f:=(dotProductBilin ℝ ℝ (castVec i)).comp g.symm.toLinearMap
       facetU f≠0 ∨ h i-facetP f*h u≠0) :
    (∀ᶠq in 𝓝 h,HasDerivAt (fun z=>HVolume A (Function.update q u z)) (gradEntry A u q) (q u))
      ∧ ContinuousAt (gradEntry A u) h:=by
  have B:∀ᶠq in 𝓝 h,∀i∈A,q i<2:=by
    apply (eventually_all_finset _).mpr;intro i hi;exact (continuous_apply i).continuousAt.eventually_lt_const (hb i hi)
  have both:∀ᶠq in 𝓝 h,HasDerivAt (fun z=>HVolume A (Function.update q u z))
       (volume (facetSection g A u q)).toReal (q u):=by
    filter_upwards [B,facet_regular_eventually u g h A reg] with q hq rq
    exact first_actual A u au compact q (fun i hi=>(hq i hi).le) (hq u au) g gu jac rq
  refine ⟨?_,?_⟩
  · filter_upwards [both] with q hq;exact hq.congr_deriv hq.deriv.symm
  · have con:=facet_section_continuous A u compact g gu id h (B.mono (fun q H i hi=>(H i hi).le))
        reg (fun i=>(continuous_apply i).continuousAt)
    apply con.congr;filter_upwards [both] with q hq;exact hq.deriv.symm
theorem facet_chart_from_hv {n:ℕ} (P:ReflexiveHV (Fin (n+1))) (A:Finset (Fin (n+1)→ℤ))
    (sub:A⊆P.normals) (same:bodyOn A=bodyOn P.normals) (u:Fin (n+1)→ℤ) (hu:u∈A)
    (exposed:∃x:Fin (n+1)→ℝ,dotProduct (castVec u) x=1 ∧ ∀v∈A,v≠u→dotProduct (castVec v) x<1):
    ∃e:(Fin (n+1)→ℤ)≃ₗ[ℤ]ℤ×(Fin n→ℤ),∀x,(facetChart e x).1=dotProduct (castVec u) x:=by
  obtain ⟨x,hx,hs⟩:=exposed
  have hmem:x∈bodyOn P.normals:=by
    rw [←same];intro i hi;by_cases eq:i=u
    · simpa [eq] using hx.le
    · exact (hs i hi eq).le
  obtain ⟨w,_,hw,_⟩:=common_lattice_vertex P (sub hu) (sub hu) hmem hx hx
  obtain ⟨e,he⟩:=exists_facet_unimodular_chart u w hw
  exact ⟨e,facetChart_height u e he⟩

set_option maxHeartbeats 600000 in
/-- All actual directional first derivatives of Lebesgue volume for an
arbitrary exact reflexive polytope after removing redundant normals. -/
theorem hv_volume_line_first {n:ℕ} (P:ReflexiveHV (Fin (n+1))) (A:Finset (Fin (n+1)→ℤ))
    (sub:A⊆P.normals) (same:bodyOn A=bodyOn P.normals)
    (exposed:∀u∈A,∃x:Fin (n+1)→ℝ,dotProduct (castVec u) x=1 ∧ ∀v∈A,v≠u→dotProduct (castVec v) x<1)
    (y:(Fin (n+1)→ℤ)→ℝ) :
    HasDerivAt (fun t=>HVolume A (fun i=>1+t*y i)) (∑i∈A,y i*gradEntry A i (fun _=>1)) 0:=by
  classical
  have H:∀i∈A,(∀ᶠq in 𝓝 (fun _:Fin (n+1)→ℤ=>(1:ℝ)),HasDerivAt (fun z=>HVolume A (Function.update q i z)) (gradEntry A i q) (q i))
    ∧ ContinuousAt (gradEntry A i) (fun _=>1):=by
    intro i hi;obtain ⟨e,gu⟩:=facet_chart_from_hv P A sub same i hi (exposed i hi)
    exact grad_reg_neighbourhood A i hi (same ▸ hv_compact P) _ (fun _ _=>by norm_num) _ gu (facetChart_preserving e)
      (fun j _ ne=>facet_slice_reg i j ne _ gu)
  have hd:=line_derivative_finset (HVolume A) A (gradEntry A) (fun _=>1) y
    (fun i hi=>(H i hi).1) (fun i hi=>(H i hi).2)
  apply hd.congr_of_eventuallyEq
  apply Eventually.of_forall;intro t
  apply congrArg (fun s:Set (Fin (n+1)→ℝ)=>(volume s).toReal);ext x;change (∀i∈A,_≤_)↔_
  constructor <;> intro H i hi <;> simpa [hi] using H i hi

theorem volume_translate {n:ℕ} (A:Finset (Fin n→ℤ)) (h:(Fin n→ℤ)→ℝ) (w:Fin n→ℝ):
    HVolume A (fun i=>h i+dotProduct (castVec i) w)=HVolume A h:=by
  unfold HVolume
  have E:heightBody A (fun i=>h i+dotProduct (castVec i) w)=(fun x=>x+(-w)) ⁻¹' heightBody A h:=by
    ext x;change (∀i∈A,_≤_)↔(∀i∈A,_≤_)
    simp only [←sub_eq_add_neg,dotProduct_sub,sub_le_iff_le_add]
  rw [E,measure_preimage_add_right]
theorem volume_dilate {n:ℕ} (A:Finset (Fin n→ℤ)) (h:(Fin n→ℤ)→ℝ) (c:ℝ) (hc:0<c):
    HVolume A (fun i=>c*h i)=c^n* HVolume A h:=by
  unfold HVolume
  have E:heightBody A (fun i=>c*h i)=c • heightBody A h:=by
    ext x
    constructor
    · intro hx;refine ⟨c⁻¹ • x,?_,by simp [smul_smul,hc.ne']⟩;intro i hi
      rw [dotProduct_smul,smul_eq_mul,←div_eq_inv_mul,(div_le_iff₀ hc)];simpa [mul_comm] using hx i hi
    · rintro ⟨y,hy,rfl⟩ i hi;rw [dotProduct_smul,smul_eq_mul];exact mul_le_mul_of_nonneg_left (hy i hi) hc.le
  rw [E,Measure.addHaar_smul_of_nonneg volume hc.le,Module.finrank_pi,Fintype.card_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hc.le _)]
theorem volume_base_pos {n:ℕ} (A:Finset (Fin n→ℤ)) (hc:IsCompact (bodyOn A)):
    0<HVolume A (fun _=>1):=by
  have H:bodyOn A∈𝓝 (0:Fin n→ℝ):=by
    apply (eventually_all_finset _).mpr;intro i _
    have c:ContinuousAt (fun x:Fin n→ℝ=>dotProduct (castVec i) x) 0:=(dotProductBilin ℝ ℝ (castVec i)).continuous_of_finiteDimensional.continuousAt
    apply c.eventually_le_const;simp
  exact ENNReal.toReal_pos (volume.measure_pos_of_mem_nhds H).ne' hc.measure_lt_top.ne

/-- Raw facet gradient has total mass n times body volume and exactly
vanishing vector barycentre, derived by global scaling and translation. -/
theorem hv_gradient_moments {n:ℕ} (P:ReflexiveHV (Fin (n+1))) (A:Finset (Fin (n+1)→ℤ))
    (sub:A⊆P.normals) (same:bodyOn A=bodyOn P.normals)
    (exposed:∀u∈A,∃x:Fin (n+1)→ℝ,dotProduct (castVec u) x=1 ∧ ∀v∈A,v≠u→dotProduct (castVec v) x<1):
    (∑i∈A,gradEntry A i (fun _=>1))=(n+1:ℕ)*HVolume A (fun _=>1) ∧
     ∀w:Fin (n+1)→ℝ,(∑i∈A,dotProduct (castVec i) w*gradEntry A i (fun _=>1))=0:=by
  let V:=HVolume A (fun _=>1)
  constructor
  · have H:=hv_volume_line_first P A sub same exposed (fun _=>1)
    have E:(fun t:ℝ=>HVolume A (fun _=>1+t*1))=ᶠ[𝓝 0](fun t=>(1+t)^(n+1)*V):=by
      filter_upwards [lt_mem_nhds (by norm_num: (-1:ℝ)<0)] with t ht
      simpa [V] using volume_dilate A (fun _=>1) (1+t) (by linarith)
    have D:=((hasDerivAt_id (0:ℝ)).const_add 1).pow (n+1)
    have v:HasDerivAt (fun t:ℝ=>(1+t)^(n+1)*V) ((n+1:ℕ)*V) 0:=by
      simpa using D.mul_const V
    simpa [V] using H.unique (v.congr_of_eventuallyEq E)
  · intro w
    have H:=hv_volume_line_first P A sub same exposed (fun i=>dotProduct (castVec i) w)
    have E:∀t:ℝ,HVolume A (fun i=>1+t*dotProduct (castVec i) w)=V:=by
      intro t;simpa [V,dotProduct_smul,smul_eq_mul] using volume_translate A (fun _=>1) (t • w)
    exact H.unique ((hasDerivAt_const (0:ℝ) V).congr_of_eventuallyEq (Eventually.of_forall E))
end DouaiSharp
#print axioms DouaiSharp.hv_gradient_moments
