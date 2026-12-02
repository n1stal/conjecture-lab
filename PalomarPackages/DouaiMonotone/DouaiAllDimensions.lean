module
public import DouaiUniform
public import EhrhartExistence
public import OneDimCount

@[expose] public section

open Set Finset Filter DouaiStellar DouaiStar DouaiBarycentric Polynomial
open scoped Topology
namespace DouaiSharp
noncomputable def ehrhartStar {D:Type*} [Fintype D] [DecidableEq D] (P:ReflexiveHV D):ℤ[X]:=
  Classical.choose P.exists_ehrhartNumerator
theorem ehrhartStar_spec {D:Type*} [Fintype D] [DecidableEq D] (P:ReflexiveHV D):
    IsEhrhartNumerator P (ehrhartStar P):=Classical.choose_spec P.exists_ehrhartNumerator
noncomputable def varianceExcess {D:Type*} [Fintype D] [DecidableEq D] (P:ReflexiveHV D):ℝ:=
  (centeredSecondMoment (ehrhartStar P) (Fintype.card D):ℝ)/(hMass (ehrhartStar P):ℝ)-(Fintype.card D:ℝ)/12
theorem excess_dim_succ {k:ℕ} (P:ReflexiveHV (Dim k)):
    sharpConstant<varianceExcess P:=by
  have H:=(ehrhart_variance_excess P (ehrhartStar P) (ehrhartStar_spec P)).2
  simpa [varianceExcess,Dim,Coord,Fintype.card_sum] using H
theorem excess_dim_one (P:ReflexiveHV (Fin 1)):varianceExcess P=1/6:=by
  obtain ⟨hm,hv⟩:=one_dim_moments P (ehrhartStar_spec P)
  unfold varianceExcess;rw [Fintype.card_fin,hm,hv];norm_num
/-- Rename lattice coordinates, preserving exactly the finite integral
vertices and facet normals, the convex hull, every dilate count, and h*. -/
noncomputable def coordTrans {D E:Type*} (e:D≃E) {R:Type*} (x:D→R):E→R:=fun j=>x (e.symm j)
theorem coordTrans_injective {D E R:Type*} (e:D≃E):Function.Injective (@coordTrans D E e R):=by
  intro x y he;ext i;have h:=congrFun he (e i);simpa [coordTrans] using h
theorem coordTrans_scalar {D E:Type*} [Fintype D] [Fintype E] (e:D≃E) (u x:RV D):
    scalar (coordTrans e u) (coordTrans e x)=scalar u x:=by
  exact e.symm.sum_comp (fun i=>u i*x i)
theorem coordTrans_dot {D E:Type*} [Fintype D] [Fintype E] (e:D≃E) (u x:LV D):
    dotI (coordTrans e u) (coordTrans e x)=dotI u x:=e.symm.sum_comp (fun i=>u i*x i)
noncomputable def transportPoly {D E:Type*} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    (e:D≃E) (P:ReflexiveHV D):ReflexiveHV E where
  vertices:=P.vertices.image (coordTrans e)
  normals:=P.normals.image (coordTrans e)
  normals_nonempty:=P.normals_nonempty.image _
  vertex_bound:=by
    rintro u hu v hv
    obtain ⟨a,ma,rfl⟩:=mem_image.mp hu
    obtain ⟨b,mb,rfl⟩:=mem_image.mp hv
    change scalar (coordTrans e (castVec a)) (coordTrans e (castVec b))≤1;rw [coordTrans_scalar];exact P.vertex_bound _ ma _ mb
  hv:=by
    intro x hx
    let x':=coordTrans e.symm x
    have ex:coordTrans e x'=x:=by ext i;simp [x',coordTrans]
    have hb:∀u∈P.normals,scalar (castVec u) x'≤1:=by
      intro u hu;rw [←coordTrans_scalar e,ex];exact hx _ (mem_image.mpr ⟨u,hu,rfl⟩)
    obtain ⟨c,hc,one⟩:=P.hv x' hb
    let b:=fun v:LV E=>c (coordTrans e.symm v)
    have red:∀v:LV D,b (coordTrans e v)=c v:=by intro v;unfold b;congr 1;ext;simp [coordTrans]
    refine ⟨b,⟨?_,?_⟩,?_⟩
    · intro v hv;obtain ⟨w,hw,rfl⟩:=mem_image.mp hv;rw [red];exact hc.1 w hw
    · ext j;change (∑v∈P.vertices.image (coordTrans e),b v*(v j:ℝ))=x j
      rw [sum_image (fun _ _ _ _ eq=>coordTrans_injective e eq)];simp only [red,coordTrans]
      have h:=congrFun hc.2 (e.symm j);change (∑v∈P.vertices,c v*(v (e.symm j):ℝ))=x (e (e.symm j)) at h;simpa using h
    · rw [sum_image (fun _ _ _ _ eq=>coordTrans_injective e eq)];simp only [red,one]
theorem transport_count {D E:Type*} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    (e:D≃E) (P:ReflexiveHV D) (k:ℕ):(transportPoly e P).dilateCount k=P.dilateCount k:=by
  classical
  have H:∀x:LV D,P.height x≤k ↔ (transportPoly e P).height (coordTrans e x)≤k:=by
    intro x;rw [P.height_le_iff,(transportPoly e P).height_le_iff];constructor
    · intro hc v hv;obtain ⟨w,hw,rfl⟩:=mem_image.mp hv;rw [coordTrans_dot];exact hc w hw
    · intro hc v hv;rw [←coordTrans_dot e];exact hc _ (mem_image.mpr ⟨v,hv,rfl⟩)
  let f:{x:LV D//P.height x≤k}→{x:LV E//(transportPoly e P).height x≤k}:=fun x=>⟨coordTrans e x.1,(H x.1).mp x.2⟩
  have inj:Function.Injective f:=fun x y eq=>Subtype.ext (coordTrans_injective e (congrArg Subtype.val eq))
  have sur:Function.Surjective f:=by
    rintro ⟨v,hv⟩;let w:=coordTrans e.symm v
    have ew:coordTrans e w=v:=by ext;simp [coordTrans,w]
    exact ⟨⟨w,(H w).mpr (ew ▸ hv)⟩,Subtype.ext ew⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)).symm
theorem transport_star {D E:Type*} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    (e:D≃E) (P:ReflexiveHV D):ehrhartStar (transportPoly e P)=ehrhartStar P:=by
  apply ehrhartNumerator_unique (transportPoly e P) (ehrhartStar_spec _)
  intro k;rw [ehrhartStar_spec P k,Fintype.card_congr e];unfold dilatePoly
  simp_rw [transport_count e P]
theorem transport_excess {D E:Type*} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    (e:D≃E) (P:ReflexiveHV D):varianceExcess (transportPoly e P)=varianceExcess P:=by
  unfold varianceExcess;rw [transport_star,Fintype.card_congr e]
/-- Nonconditional dimension-free answer to Douai's question, in the
unrestricted finite H/V model and all positive finite dimensions. -/
theorem varianceExcess_gt_sylvester {D:Type*} [Fintype D] [DecidableEq D]
    (P:ReflexiveHV D) (hd:0<Fintype.card D):sharpConstant<varianceExcess P:=by
  classical
  by_cases one:Fintype.card D=1
  · let e:D≃Fin 1:=Fintype.equivOfCardEq (by simpa using one)
    rw [←transport_excess e P,excess_dim_one]
    exact sharpConstant_decimal.2.trans (by norm_num)
  · let k:=Fintype.card D-2
    have card:Fintype.card D=k+2:=by dsimp only [k];omega
    let e:D≃Dim k:=Fintype.equivOfCardEq (by simpa [Dim,Coord,Fintype.card_sum] using card)
    rw [←transport_excess e P];exact excess_dim_succ _
end DouaiSharp
#print axioms DouaiSharp.varianceExcess_gt_sylvester
#print axioms DouaiSharp.excess_dim_one
