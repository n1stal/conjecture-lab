module
public import SupportSymmetry

@[expose] public section

open Matrix MeasureTheory Set Finset Filter DouaiStellar DouaiBarycentric
open scoped Topology Pointwise
namespace DouaiSharp
theorem as_subtype_sum {I:Type*} (A:Finset I) (f:I→ℝ):
    (∑i:↥A,f i.1)=∑i∈A,f i:=Finset.sum_attach A f
theorem as_subtype_two {I:Type*} (A:Finset I) (f:I→I→ℝ):
    (∑i:↥A,∑j:↥A,f i.1 j.1)=∑i∈A,∑j∈A,f i j:=by
  simp_rw [fun i:↥A=>as_subtype_sum A (f i.1)];exact as_subtype_sum A (fun i=>∑j∈A,f i j)
noncomputable def areaScale {n:ℕ} (A:Finset (Fin (n+2)→ℤ)):ℝ:=(n+2:ℕ)*HVolume A (fun _=>1)
noncomputable def ridgeScale {n:ℕ} (A:Finset (Fin (n+2)→ℤ)):ℝ:=(n+1:ℕ)*areaScale A
noncomputable def areaWeight {n:ℕ} (A:Finset (Fin (n+2)→ℤ)) (u:Fin (n+2)→ℤ):ℝ:=
  gradEntry A u (fun _=>1)/areaScale A
noncomputable def ridgeMatrix {n:ℕ} (A:Finset (Fin (n+2)→ℤ)) (u v:Fin (n+2)→ℤ):ℝ:=
  hessianEntry A u v/ridgeScale A
theorem scale_pos {n:ℕ} (A:Finset (Fin (n+2)→ℤ)) (hc:IsCompact (bodyOn A)):
    0<areaScale A ∧ 0<ridgeScale A:=by
  have v:=volume_base_pos A hc
  have a:0<areaScale A:=by unfold areaScale;positivity
  exact ⟨a,by unfold ridgeScale;positivity⟩
theorem hv_weights_normalized {n:ℕ} (P:ReflexiveHV (Fin (n+2))) (A:Finset (Fin (n+2)→ℤ))
    (sub:A⊆P.normals) (same:bodyOn A=bodyOn P.normals) (exp:∀u∈A,exposedAt A u):
    (∀i∈A,0≤areaWeight A i) ∧ (∑i∈A,areaWeight A i)=1 ∧
    (∀k:Fin (n+2),(∑i∈A,areaWeight A i*(i k:ℝ))=0) ∧
    (∀i∈A,(∑j∈A,ridgeMatrix A i j)=areaWeight A i) ∧
    (∀i∈A,∀j∈A,i≠j→0≤ridgeMatrix A i j):=by
  classical
  have hc:IsCompact (bodyOn A):=same ▸ hv_compact P
  obtain ⟨ap,rp⟩:=scale_pos A hc
  obtain ⟨mass,bal⟩:=hv_gradient_moments P A sub same exp
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi;apply div_nonneg _ ap.le
    obtain ⟨e,gu⟩:=facet_chart_from_hv P A sub same i hi (exp i hi)
    have H:=first_actual A i hi hc (fun _=>1) (fun _ _=>by norm_num) (by norm_num) _ gu (facetChart_preserving e)
      (fun j _ ne=>facet_slice_reg i j ne _ gu)
    have eq:gradEntry A i (fun _=>1)=(volume (facetSection (facetChart e) A i (fun _=>1))).toReal:=H.deriv
    rw [eq];exact ENNReal.toReal_nonneg
  · simp only [areaWeight,←sum_div];rw [show (∑i∈A,gradEntry A i (fun _=>1))=areaScale A from mass,div_self ap.ne']
  · intro k;have H:=bal (Pi.single k 1)
    simp only [dotProduct_single_one] at H
    calc
      _ = (∑i∈A,(i k:ℝ)*gradEntry A i (fun _=>1))/areaScale A:=by
        rw [sum_div];apply sum_congr rfl;intro i _;unfold areaWeight;ring
      _=0:=by change (∑i∈A,castVec i k*gradEntry A i (fun _=>1))/areaScale A=0;rw [H,zero_div]
  · intro i hi;simp only [ridgeMatrix,←sum_div,hessian_row A i hi,areaWeight,ridgeScale]
    field_simp
  · intro i hi j hj ne
    have H:=(hv_sec_regular P A sub same exp hi hj ne).2.2
    exact div_nonneg (by simpa [hessianEntry,Ne.symm ne] using H) rp.le
theorem heightBody_support {n:ℕ} (A:Finset (Fin n→ℤ)) (h:(Fin n→ℤ)→ℝ):
    heightBody A h=supportBody (fun i:↥A=>castVec i.1) (fun i=>h i.1):=by
  ext x;change (∀i∈A,dotProduct (castVec i) x≤h i) ↔ (∀i:↥A,dotProduct (castVec i.1) x≤h i.1);simp

/-- Brunn–Minkowski support Hessian bound with no local geometric or
analytic assumptions: all ingredients come from the finite vertex/facet model. -/
theorem hv_ridge_quadratic {n:ℕ} (P:ReflexiveHV (Fin (n+2))) (A:Finset (Fin (n+2)→ℤ))
    (sub:A⊆P.normals) (same:bodyOn A=bodyOn P.normals) (exp:∀u∈A,exposedAt A u)
    (x:(Fin (n+2)→ℤ)→ℝ):
    (∑i∈A,∑j∈A,ridgeMatrix A i j*(x i*x j))≤(∑i∈A,areaWeight A i*x i)^2:=by
  classical
  have hc:IsCompact (bodyOn A):=same ▸ hv_compact P
  obtain ⟨ap,rp⟩:=scale_pos A hc
  obtain ⟨_,mass,_,row,_⟩:=hv_weights_normalized P A sub same exp
  let a:=fun i:↥A=>areaWeight A i.1
  let M:=fun i j:↥A=>ridgeMatrix A i.1 j.1
  let u:=fun i:↥A=>castVec i.1
  have base:IsCompact (supportBody u (fun _=>1)):=by rw [←bodyOn_as_support];exact hc
  have unit:(∑i,a i)=1:=by simpa [a,Finset.sum_attach] using mass
  have symmetric:∀i j,M i j=M j i:=fun i j=>congrArg (fun z=>z/ridgeScale A) (hessian_symmetric P A sub same exp i.2 j.2)
  have rows:∀i,∑j,M i j=a i:=by intro i;simpa [M,a,Finset.sum_attach] using row i.1 i.2
  have peano:∀y:↥A→ℝ,(∑i,a i*y i)=0→∀e:ℝ,0<e→∃δ:ℝ,0<δ ∧ ∀t:ℝ,|t|<δ→
      |(volume (supportBody u (fun i=>1+t*y i))).toReal -(volume (supportBody u (fun _=>1))).toReal
        -t^2*(ridgeScale A/2*(∑i,∑j,M i j*(y i*y j)))|≤e*t^2:=by
    intro y z e ep
    let l:=fun j=>if p:j∈A then y ⟨j,p⟩ else 0
    have ly:∀i:↥A,l i.1=y i:=fun i=>dite_eq_left i.2
    have zer:(∑i∈A,l i*gradEntry A i (fun _=>1))=0:=by
      have hh:(∑i:↥A,l i.1*gradEntry A i.1 (fun _=>1))=(∑i:↥A,a i*y i)*areaScale A:=by
        rw [sum_mul];apply sum_congr rfl;intro i _;rw [ly];unfold a areaWeight;field_simp
      rw [z,zero_mul,as_subtype_sum A (fun i=>l i*gradEntry A i (fun _=>1))] at hh;exact hh
    have V:∀t:ℝ,HVolume A (fun i=>1+t*l i)=(volume (supportBody u (fun i=>1+t*y i))).toReal:=by
      intro t;unfold HVolume;rw [heightBody_support];simp only [ly,u]
    have E: (∑i∈A,l i*(∑j∈A,l j*hessianEntry A i j))/2 =ridgeScale A/2*(∑i,∑j,M i j*(y i*y j)):=by
      have main:(∑i:↥A,l i.1*(∑j:↥A,l j.1*hessianEntry A i.1 j.1))=(∑i,∑j,M i j*(y i*y j))*ridgeScale A:=by
        rw [sum_mul];apply sum_congr rfl;intro i _
        rw [mul_sum,sum_mul];apply sum_congr rfl;intro j _
        rw [ly,ly];unfold M ridgeMatrix;field_simp
      simp_rw [fun i:↥A=>as_subtype_sum A (fun j=>l j*hessianEntry A i.1 j)] at main
      rw [as_subtype_sum A (fun i=>l i*(∑j∈A,l j*hessianEntry A i j))] at main
      rw [main];ring
    obtain ⟨δ,pδ,H⟩:=hv_volume_peano P A sub same exp l e ep
    refine ⟨δ,pδ,?_⟩;intro t ht
    have h:=H t ht;rw [V,zer,mul_zero,sub_zero,E] at h;simpa [HVolume,heightBody_support,u] using h
  have H:=support_hessian_quadratic u base a M unit symmetric rows _ (half_pos rp) peano (fun i=>x i.1)
  change (∑i:↥A,∑j:↥A,ridgeMatrix A i.1 j.1*(x i.1*x j.1))≤(∑i:↥A,areaWeight A i.1*x i.1)^2 at H
  rw [as_subtype_two A (fun i j=>ridgeMatrix A i j*(x i*x j)),as_subtype_sum A (fun i=>areaWeight A i*x i)] at H;exact H
end DouaiSharp
#print axioms DouaiSharp.hv_ridge_quadratic
