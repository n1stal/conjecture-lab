module
public import IntervalDefinitions
public import IntervalClosure
@[expose] public section
open Set Filter Topology MeasureTheory Finset EhrhartCluster
namespace BraunQuestion
theorem intervalBody_equal {r:ℕ}(V:Finset ((Fin r→ℤ)×(Unit→ℤ))):
    body (layerKeys V) (layerC V)=finiteIntervalBody V:=grouped_body V
theorem intervalSlices_equal {r:ℕ}(V:Finset ((Fin r→ℤ)×(Unit→ℤ))):
    finiteIntervalSlices V=slices (layerKeys V) (layerC V):=by
  funext m
  simp only [finiteIntervalSlices,slices,intervalBody_equal]
theorem intervalVector_equal {d r:ℕ}(hr:r+1=d)(V:Finset ((Fin r→ℤ)×(Unit→ℤ))):
    finiteIntervalVector (d:=d) V=fun j=>explicitMixedLaw (fun a:↥(layerKeys V)=>a.val) (layerC V) j.val:=by
  funext j
  rw [finiteIntervalVector,←intervalBody_equal,intervalSlices_equal]
  rw [show slices (layerKeys V) (layerC V)=(fun t:ℕ=>mixedSum (fun a:↥(layerKeys V)=>a.val) (layerC V) t) from funext (slices_correct _ _)]
  simp only [explicitMixedLaw,Fintype.card_fin,Fintype.card_unit,hr]
  rfl
theorem finiteIntervalLaws_equal (d:ℕ):finiteIntervalLaws d=intervalLaws d:=by
  ext p;constructor
  · rintro ⟨r,hr,V,hV,he⟩
    exact ⟨r,hr,V,by rw [←intervalBody_equal] at hV;exact hV,he.trans (intervalVector_equal hr V)⟩
  · rintro ⟨r,hr,V,hV,he⟩
    exact ⟨r,hr,V,by rw [←intervalBody_equal];exact hV,he.trans (intervalVector_equal hr V).symm⟩
theorem finite_interval_closure (d:ℕ):{p:Fin (d+1)→ℝ|AccPt p (𝓟 (laws d))}=closure (finiteIntervalLaws d):=by
  rw [finiteIntervalLaws_equal]
  exact interval_closure_classification d
#print axioms finite_interval_closure
end BraunQuestion
