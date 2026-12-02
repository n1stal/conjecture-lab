module
public import SupportHessian

@[expose] public section

open Matrix MeasureTheory Set Finset Filter DouaiStellar DouaiBarycentric
open scoped Topology Pointwise
namespace DouaiSharp
def swapHeights {n:ℕ}:RC n≃ₗ[ℝ]RC n :=
  (LinearEquiv.prodAssoc ℝ ℝ ℝ (Fin n→ℝ)).symm.trans
   (((LinearEquiv.prodComm ℝ ℝ ℝ).prodCongr (LinearEquiv.refl ℝ (Fin n→ℝ))).trans
      (LinearEquiv.prodAssoc ℝ ℝ ℝ (Fin n→ℝ)))
theorem swapHeights_preserving {n:ℕ}:MeasurePreserving (@swapHeights n) volume volume:=by
  let e:((ℝ×ℝ)×(Fin n→ℝ))≃ᵐRC n:=MeasurableEquiv.prodAssoc
  have he:MeasurePreserving e volume volume:=volume_preserving_prodAssoc
  have hs:MeasurePreserving (Prod.swap:ℝ×ℝ→ℝ×ℝ) volume volume:=Measure.measurePreserving_swap
  exact he.comp ((hs.prod (MeasurePreserving.id volume)).comp (he.symm e))
theorem sec_from_chart {n:ℕ} (A:Finset (Fin (n+2)→ℤ)) (u v:Fin (n+2)→ℤ)
    (au:u∈A) (av:v∈A) (ne:u≠v) (compact:IsCompact (bodyOn A)) (exp:∀u∈A,exposedAt A u)
    (g:(Fin (n+2)→ℝ)≃ₗ[ℝ]RC n) (gu:∀x,(g x).1=dotProduct (castVec u) x)
    (gv:∀x,(g x).2.1=dotProduct (castVec v) x)
    (c:ℝ) (cp:0<c)
    (jac:∀T:Set (RC n),MeasurableSet T→volume (g ⁻¹' T) = ENNReal.ofReal c*volume T):
    secEntry A u v (fun _=>1)=c*(volume (ridgeSection g A)).toReal:=by
  apply HasDerivAt.deriv
  exact hPair_secondary A u v au av ne compact g gu gv c cp jac _ (fun _ _=>by constructor <;> norm_num)
    (fun i mi ni vi=>by simpa using chart_transversal A exp au av mi ne ni vi g gu gv)
theorem sec_symmetric {n:ℕ} (P:ReflexiveHV (Fin (n+2))) (A:Finset (Fin (n+2)→ℤ))
    (sub:A⊆P.normals) (same:bodyOn A=bodyOn P.normals) (exp:∀u∈A,exposedAt A u)
    {u v:Fin (n+2)→ℤ} (au:u∈A) (av:v∈A) (ne:u≠v):
    secEntry A u v (fun _=>1)=secEntry A v u (fun _=>1):=by
  classical
  by_cases hw:∃w∈P.vertices,dotProduct u w=1 ∧ dotProduct v w=1
  · obtain ⟨w,_,uw,vw⟩:=hw
    obtain ⟨e,coord,jac⟩:=exists_measured_ridge_chart u v w ne uw vw
    have hL:0<(latticeLength u v:ℝ):=by exact_mod_cast length_pos ne
    let g:=trueChart e (latticeLength u v:ℝ) hL.ne'
    have gu:∀x,(g x).1=dotProduct (castVec u) x:=fun x=>(coord x).1
    have gv:∀x,(g x).2.1=dotProduct (castVec v) x:=fun x=>(coord x).2
    let f:=g.trans swapHeights
    have jf:∀T:Set (RC n),MeasurableSet T→volume (f ⁻¹' T)=ENNReal.ofReal (latticeLength u v:ℝ)⁻¹*volume T:=by
      intro T mt
      change volume (g ⁻¹' (swapHeights ⁻¹' T))=_
      calc
        _ = ENNReal.ofReal (latticeLength u v:ℝ)⁻¹*volume (swapHeights ⁻¹' T):=jac _ (swapHeights_preserving.measurable mt)
        _ = _ := by rw [swapHeights_preserving.measure_preimage mt.nullMeasurableSet]
    rw [sec_from_chart A u v au av ne (same ▸ hv_compact P) exp g gu gv _ (inv_pos.mpr hL) jac,
        sec_from_chart A v u av au ne.symm (same ▸ hv_compact P) exp f gv gu _ (inv_pos.mpr hL) jf]
    rfl
  · have noz:¬∃w∈P.vertices,dotProduct v w=1 ∧ dotProduct u w=1:=by simpa [and_comm] using hw
    obtain ⟨e,gu⟩:=facet_chart_from_hv P A sub same u au (exp u au)
    obtain ⟨f,gv⟩:=facet_chart_from_hv P A sub same v av (exp v av)
    have U:=(secondary_disjoint_neighbourhood P A sub same u v au av ne hw _ gu (facetChart_preserving e)).self_of_nhds.deriv
    have V:=(secondary_disjoint_neighbourhood P A sub same v u av au ne.symm noz _ gv (facetChart_preserving f)).self_of_nhds.deriv
    exact U.trans V.symm
theorem hessian_symmetric {n:ℕ} (P:ReflexiveHV (Fin (n+2))) (A:Finset (Fin (n+2)→ℤ))
    (sub:A⊆P.normals) (same:bodyOn A=bodyOn P.normals) (exp:∀u∈A,exposedAt A u)
    {u v:Fin (n+2)→ℤ} (au:u∈A) (av:v∈A):hessianEntry A u v=hessianEntry A v u:=by
  by_cases eq:u=v
  · rw [eq]
  · simpa [hessianEntry,eq,Ne.symm eq] using sec_symmetric P A sub same exp au av eq

end DouaiSharp
#print axioms DouaiSharp.sec_from_chart
#print axioms DouaiSharp.hessian_symmetric
