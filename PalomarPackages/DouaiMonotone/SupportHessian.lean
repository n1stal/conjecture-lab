module
public import SupportSecondRegular
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

open Matrix MeasureTheory Set Finset Filter DouaiStellar DouaiBarycentric
open scoped Topology Pointwise
namespace DouaiSharp
abbrev exposedAt {n:ℕ} (A:Finset (Fin n→ℤ)) (u:Fin n→ℤ):Prop:=
  ∃x:Fin n→ℝ,dotProduct (castVec u) x=1 ∧ ∀v∈A,v≠u→dotProduct (castVec v) x<1
theorem hv_sec_regular {n:ℕ} (P:ReflexiveHV (Fin (n+2))) (A:Finset (Fin (n+2)→ℤ))
    (sub:A⊆P.normals) (same:bodyOn A=bodyOn P.normals) (exp:∀u∈A,exposedAt A u)
    {u v:Fin (n+2)→ℤ} (au:u∈A) (av:v∈A) (ne:u≠v):
    let h:(Fin (n+2)→ℤ)→ℝ:=fun _=>1
    (∀ᶠr in 𝓝 h,HasDerivAt (fun b=>gradEntry A u (Function.update r v b)) (secEntry A u v r) (r v))
    ∧ ContinuousAt (secEntry A u v) h ∧ 0≤secEntry A u v h:=by
  classical
  intro h;by_cases hw:∃w∈P.vertices,dotProduct u w=1 ∧ dotProduct v w=1
  · obtain ⟨w,_,uw,vw⟩:=hw
    obtain ⟨e,coord,jac⟩:=exists_measured_ridge_chart u v w ne uw vw
    have hL:0<(latticeLength u v:ℝ):=by exact_mod_cast length_pos ne
    let g:=trueChart e (latticeLength u v:ℝ) hL.ne'
    have gu:∀x,(g x).1=dotProduct (castVec u) x:=fun x=>(coord x).1
    have gv:∀x,(g x).2.1=dotProduct (castVec v) x:=fun x=>(coord x).2
    have tri:∀i∈A,i≠u→i≠v→let f:=chartForm g i
        chartU f≠0 ∨ h i-chartP f*h u-chartQ f*h v≠0:=by
      intro i mi ni vi;simpa [h] using chart_transversal A exp au av mi ne ni vi g gu gv
    have bounds:∀i∈A,h i∈Ioo (0:ℝ) 2:=by intro i _;constructor <;> norm_num [h]
    have H:=secondary_incident_neighbourhood A u v au av ne (same ▸ hv_compact P) g gu gv _ (inv_pos.mpr hL) jac h bounds tri
    have V:=hPair_secondary A u v au av ne (same ▸ hv_compact P) g gu gv _ (inv_pos.mpr hL) jac h bounds tri
    exact ⟨H.1,H.2,by rw [secEntry,V.deriv];positivity⟩
  · obtain ⟨e,gu⟩:=facet_chart_from_hv P A sub same u au (exp u au)
    have H:=secondary_disjoint_neighbourhood P A sub same u v au av ne hw _ gu (facetChart_preserving e)
    have E:secEntry A u v =ᶠ[𝓝 h] fun _=>0:=H.mono (fun _ H=>H.deriv)
    exact ⟨H.mono (fun _ H=>H.congr_deriv H.deriv.symm),continuousAt_const.congr E.symm,(le_of_eq E.eq_of_nhds.symm)⟩
theorem grad_translate {n:ℕ} (A:Finset (Fin n→ℤ)) (u:Fin n→ℤ) (h:(Fin n→ℤ)→ℝ) (w:Fin n→ℝ):
    gradEntry A u (fun i=>h i+dotProduct (castVec i) w)=gradEntry A u h:=by
  classical
  let d:=fun i:Fin n→ℤ=>dotProduct (castVec i) w
  have E:∀z:ℝ,HVolume A (Function.update (fun i=>h i+d i) u z)=HVolume A (Function.update h u (z-d u)):=by
    intro z;rw [←volume_translate A (Function.update h u (z-d u)) w]
    congr 1;funext i;by_cases eq:i=u
    · simp [eq,d]
    · simp [Function.update_of_ne eq,d]
  unfold gradEntry
  change deriv (fun z=>HVolume A (Function.update (fun i=>h i+d i) u z)) (h u+d u)=_
  rw [funext E,deriv_comp_sub_const (fun z=>HVolume A (Function.update h u z))];simp
theorem grad_dilate {n:ℕ} (A:Finset (Fin (n+1)→ℤ)) (u:Fin (n+1)→ℤ) (h:(Fin (n+1)→ℤ)→ℝ)
    (c:ℝ) (hc:0<c):gradEntry A u (fun i=>c*h i)=c^n * gradEntry A u h:=by
  classical
  have E:∀z:ℝ,HVolume A (Function.update (fun i=>c*h i) u z)=
      c^(n+1)*HVolume A (Function.update h u (c⁻¹*z)):=by
    intro z;rw [←volume_dilate A (Function.update h u (c⁻¹*z)) c hc]
    congr 1;funext i;by_cases eq:i=u
    · simp [eq,hc.ne']
    · simp [Function.update_of_ne eq]
  unfold gradEntry;rw [funext E,deriv_const_mul_field,deriv_comp_mul_left c⁻¹ (fun z=>HVolume A (Function.update h u z))]
  rw [smul_eq_mul,←mul_assoc,pow_succ];simp [hc.ne']
theorem grad_depends {n:ℕ} (A:Finset (Fin n→ℤ)) (u:Fin n→ℤ) (au:u∈A) {h q:(Fin n→ℤ)→ℝ}
    (eq:∀i∈A,h i=q i):gradEntry A u h=gradEntry A u q:=by
  classical
  unfold gradEntry;rw [eq u au];congr 1;funext z;apply congrArg (fun s:Set (Fin n→ℝ)=>(volume s).toReal)
  ext x;change (∀i∈A,_≤_)↔_;constructor <;> intro H i hi
  · by_cases e:i=u
    · simpa [e] using H i hi
    · simpa [Function.update_of_ne e,eq i hi] using H i hi
  · by_cases e:i=u
    · simpa [e] using H i hi
    · simpa [Function.update_of_ne e,eq i hi] using H i hi

/-- All first-order changes in the true facet-volume gradient, including
the moving facet itself. Translation along any height-one vector makes
the i-th support fixed; its effect is then absorbed by all other facets. -/
theorem hv_grad_line {n:ℕ} (P:ReflexiveHV (Fin (n+2))) (A:Finset (Fin (n+2)→ℤ))
    (sub:A⊆P.normals) (same:bodyOn A=bodyOn P.normals) (exp:∀u∈A,exposedAt A u)
    (u:Fin (n+2)→ℤ) (au:u∈A) (w:Fin (n+2)→ℝ) (uw:dotProduct (castVec u) w=1)
    (y:(Fin (n+2)→ℤ)→ℝ):
    HasDerivAt (fun t=>gradEntry A u (fun i=>1+t*y i))
      (∑j∈A.erase u,(y j-y u*dotProduct (castVec j) w)*secEntry A u j (fun _=>1)) 0:=by
  classical
  let h:(Fin (n+2)→ℤ)→ℝ:=fun _=>1
  let z:=fun j=>y j-y u*dotProduct (castVec j) w
  have H:=line_derivative_finset (gradEntry A u) (A.erase u) (secEntry A u) h z
    (fun j hj=>(hv_sec_regular P A sub same exp au (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm).1)
    (fun j hj=>(hv_sec_regular P A sub same exp au (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm).2.1)
  apply H.congr_of_eventuallyEq
  apply Eventually.of_forall;intro t;dsimp only
  rw [←grad_translate A u (fun j=>if j∈A.erase u then h j+t*z j else h j) ((t*y u) • w)]
  apply grad_depends A u au;intro j hj
  by_cases eq:j=u
  · simp [eq,h,uw,dotProduct_smul,smul_eq_mul]
  · simp [mem_erase.mpr ⟨eq,hj⟩,h,z,dotProduct_smul,smul_eq_mul];ring

noncomputable def hessianEntry {n:ℕ} (A:Finset (Fin (n+2)→ℤ)) (u v:Fin (n+2)→ℤ):ℝ:=
  if v=u then (n+1:ℕ)*gradEntry A u (fun _=>1)-∑j∈A.erase u,secEntry A u j (fun _=>1)
  else secEntry A u v (fun _=>1)
theorem hessian_row {n:ℕ} (A:Finset (Fin (n+2)→ℤ)) (u:Fin (n+2)→ℤ) (au:u∈A):
    (∑j∈A,hessianEntry A u j)=(n+1:ℕ)*gradEntry A u (fun _=>1):=by
  classical
  rw [←add_sum_erase _ _ au];simp only [hessianEntry]
  rw [sum_congr rfl (fun j hj=>ite_eq_right (mem_erase.mp hj).1)];simp
theorem hv_grad_hessian {n:ℕ} (P:ReflexiveHV (Fin (n+2))) (A:Finset (Fin (n+2)→ℤ))
    (sub:A⊆P.normals) (same:bodyOn A=bodyOn P.normals) (exp:∀u∈A,exposedAt A u)
    (u:Fin (n+2)→ℤ) (au:u∈A) (y:(Fin (n+2)→ℤ)→ℝ):
    HasDerivAt (fun t=>gradEntry A u (fun i=>1+t*y i)) (∑j∈A,y j*hessianEntry A u j) 0:=by
  classical
  obtain ⟨w,uw,_⟩:=exp u au
  let G:=gradEntry A u (fun _=>1)
  let M:=fun j=>secEntry A u j (fun _=>1)
  let d:=fun j=>dotProduct (castVec j) w
  have E:(fun t:ℝ=>gradEntry A u (fun _=>1+t*1))=ᶠ[𝓝 0](fun t=>(1+t)^(n+1)*G):=by
    filter_upwards [lt_mem_nhds (by norm_num: (-1:ℝ)<0)] with t ht
    simpa [G] using grad_dilate A u (fun _=>1) (1+t) (by linarith)
  have D:=((hasDerivAt_id (0:ℝ)).const_add 1).pow (n+1)
  have dd:HasDerivAt (fun t:ℝ=>(1+t)^(n+1)*G) ((n+1:ℕ)*G) 0:=by simpa using D.mul_const G
  have H:=(hv_grad_line P A sub same exp u au w uw (fun _=>1)).unique (dd.congr_of_eventuallyEq E)
  change (∑j∈A.erase u,((1:ℝ)-1*d j)*M j)=(n+1:ℕ)*G at H
  simp only [one_mul,sub_mul,sum_sub_distrib] at H
  apply (hv_grad_line P A sub same exp u au w uw y).congr_deriv
  change (∑j∈A.erase u,(y j-y u*d j)*M j)=(∑j∈A,y j*hessianEntry A u j)
  rw [←add_sum_erase _ _ au]
  have off:∀j∈A.erase u,hessianEntry A u j=M j:=fun j hj=>ite_eq_right (mem_erase.mp hj).1
  simp_rw [sub_mul,sum_sub_distrib,mul_assoc]
  simp only [←mul_sum]
  have ir:hessianEntry A u u=(n+1:ℕ)*G-∑j∈A.erase u,M j:=ite_eq_left rfl
  rw [ir,sum_congr rfl (fun j hj=>congrArg (fun z=>y j*z) (off j hj))]
  rw [←H];ring

theorem volume_depends {n:ℕ} (A:Finset (Fin n→ℤ)) {h q:(Fin n→ℤ)→ℝ}
    (eq:∀i∈A,h i=q i):HVolume A h=HVolume A q:=by
  apply congrArg (fun s:Set (Fin n→ℝ)=>(volume s).toReal)
  ext x;change (∀i∈A,_≤_)↔_;constructor <;> intro H i hi
  · rw [←eq i hi];exact H i hi
  · rw [eq i hi];exact H i hi
theorem hv_volume_line_neighbourhood {n:ℕ} (P:ReflexiveHV (Fin (n+1))) (A:Finset (Fin (n+1)→ℤ))
    (sub:A⊆P.normals) (same:bodyOn A=bodyOn P.normals) (exp:∀u∈A,exposedAt A u)
    (y:(Fin (n+1)→ℤ)→ℝ):
    ∀ᶠt in 𝓝 (0:ℝ),HasDerivAt (fun s=>HVolume A (fun i=>1+s*y i))
      (∑i∈A,y i*gradEntry A i (fun j=>1+t*y j)) t:=by
  classical
  let h:(Fin (n+1)→ℤ)→ℝ:=fun _=>1
  let q:=fun (t:ℝ) (i:Fin (n+1)→ℤ)=>1+t*y i
  have qt:Tendsto q (𝓝 0) (𝓝 h):=by
    rw [tendsto_pi_nhds];intro j
    simpa [q,h] using (show ContinuousAt (fun t:ℝ=>1+t*y j) 0 by fun_prop).tendsto
  have B:∀ᶠr in 𝓝 h,∀i∈A,r i<2:=by
    apply (eventually_all_finset _).mpr;intro i hi;exact (continuous_apply i).continuousAt.eventually_lt_const (by norm_num [h])
  have R:∀ᶠr in 𝓝 h,∀u∈A,
      (∀ᶠp in 𝓝 r,HasDerivAt (fun z=>HVolume A (Function.update p u z)) (gradEntry A u p) (p u)) ∧ ContinuousAt (gradEntry A u) r:=by
    apply (eventually_all_finset _).mpr;intro u hu
    obtain ⟨e,gu⟩:=facet_chart_from_hv P A sub same u hu (exp u hu)
    filter_upwards [B,facet_regular_eventually u (facetChart e) h A (fun j _ ne=>facet_slice_reg u j ne _ gu)] with r br rr
    exact grad_reg_neighbourhood A u hu (same ▸ hv_compact P) r br _ gu (facetChart_preserving e) rr
  filter_upwards [qt.eventually R] with t rt
  have H:=line_derivative_finset (HVolume A) A (gradEntry A) (q t) y (fun i hi=>(rt i hi).1) (fun i hi=>(rt i hi).2)
  have he:∀s:ℝ,HVolume A (fun j=>if j∈A then q t j+s*y j else q t j)=HVolume A (q (t+s)):=by
    intro s;apply volume_depends;intro j hj;simp [q,hj];ring
  have ht:HasDerivAt (fun s=>HVolume A (q (t+s))) (∑i∈A,y i*gradEntry A i (q t)) 0:=
    H.congr_of_eventuallyEq (Eventually.of_forall (fun s=>(he s).symm))
  have HH:HasDerivAt (fun s=>HVolume A (q (t+(s-t)))) (∑i∈A,y i*gradEntry A i (q t)) t:=by
    exact HasDerivAt.comp_sub_const (f:=fun a=>HVolume A (q (t+a))) t t (by simpa using ht)
  simpa [q] using HH

/-- Elementary second Peano formula at a single point; only the first
derivative in a neighbourhood and the derivative of that gradient at
zero are needed. No continuous second derivatives are assumed. -/
theorem point_peano (F D:ℝ→ℝ) (Q:ℝ) (H:∀ᶠt in 𝓝 (0:ℝ),HasDerivAt F (D t) t)
    (H2:HasDerivAt D Q 0) (e:ℝ) (ep:0<e):
    ∃δ:ℝ,0<δ ∧ ∀t:ℝ,|t|<δ→|F t-F 0-t*D 0-t^2*(Q/2)|≤e*t^2:=by
  let G:=fun t=>F t-t*D 0-t^2*(Q/2)
  let d:=fun t=>D t-D 0-t*Q
  have dsmall:∀ᶠt in 𝓝 (0:ℝ),‖d t‖≤e*|t|:=by
    simpa [d,Real.norm_eq_abs,smul_eq_mul] using H2.isLittleO.bound ep
  have hG:∀ᶠt in 𝓝 (0:ℝ),HasDerivAt G (d t) t:=by
    filter_upwards [H] with t ht
    have HD:=(ht.sub ((hasDerivAt_id t).mul_const (D 0))).sub (((hasDerivAt_id t).pow 2).mul_const (Q/2))
    apply HD.congr_deriv;dsimp [d];ring
  obtain ⟨δ,pδ,hδ⟩:=Metric.mem_nhds_iff.mp (dsmall.and hG)
  refine ⟨δ,pδ,?_⟩;intro t ht
  let S:=Icc (-|t|) |t|
  have get:∀z∈S,‖d z‖≤e*|t| ∧ HasDerivAt G (d z) z:=by
    intro z hz;have bnd:|z|≤|t|:=abs_le.mpr hz
    obtain ⟨sd,hd⟩:=hδ (show z∈Metric.ball (0:ℝ) δ by simpa [Real.dist_eq] using bnd.trans_lt ht)
    exact ⟨sd.trans (mul_le_mul_of_nonneg_left bnd ep.le),hd⟩
  have z0:(0:ℝ)∈S:=⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
  have zt:t∈S:=⟨neg_abs_le _,le_abs_self _⟩
  have bound:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=G) (f':=d)
    (fun z (hz:z∈S)=>(get z hz).2.hasDerivWithinAt) (fun z hz=>(get z hz).1) (convex_Icc ..) z0 zt
  have eq:G t-G 0=F t-F 0-t*D 0-t^2*(Q/2):=by dsimp [G];ring
  rw [eq,Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,mul_assoc,←sq, sq_abs] at bound
  exact bound

theorem hv_volume_peano {n:ℕ} (P:ReflexiveHV (Fin (n+2))) (A:Finset (Fin (n+2)→ℤ))
    (sub:A⊆P.normals) (same:bodyOn A=bodyOn P.normals) (exp:∀u∈A,exposedAt A u)
    (y:(Fin (n+2)→ℤ)→ℝ) (e:ℝ) (ep:0<e):
    ∃δ:ℝ,0<δ ∧ ∀t:ℝ,|t|<δ→
      |HVolume A (fun i=>1+t*y i)-HVolume A (fun _=>1)-t*(∑i∈A,y i*gradEntry A i (fun _=>1))
        -t^2*((∑i∈A,y i*(∑j∈A,y j*hessianEntry A i j))/2)|≤e*t^2:=by
  let F:=fun t:ℝ=>HVolume A (fun i=>1+t*y i)
  let D:=fun t:ℝ=>∑i∈A,y i*gradEntry A i (fun j=>1+t*y j)
  have first:=hv_volume_line_neighbourhood P A sub same exp y
  have second:HasDerivAt D (∑i∈A,y i*(∑j∈A,y j*hessianEntry A i j)) 0:=by
    apply HasDerivAt.fun_sum;intro i hi;exact (hv_grad_hessian P A sub same exp i hi y).const_mul _
  simpa [F,D] using point_peano F D _ first second e ep
end DouaiSharp
#print axioms DouaiSharp.hv_volume_peano
