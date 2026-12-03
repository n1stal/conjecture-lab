module
public import LeverageRank
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
namespace GillBell
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {E : Type} [Fintype E]

/-- Half-leverage coordinate condition bounds the actual Euclidean subspace
dimension by half the ambient coordinate count. -/
theorem half_leverage_subspace (U:Submodule ℝ (EuclideanSpace ℝ E))
    (h:∀ z:U,∀ e:E,2*((z:EuclideanSpace ℝ E) e)^2≤∑ f,((z:EuclideanSpace ℝ E) f)^2) :
    2*Module.finrank ℝ U≤Fintype.card E := by
  classical
  let b:=stdOrthonormalBasis ℝ U
  let T:Fin (Module.finrank ℝ U)→E→ℝ:=fun i e=>(b i:EuclideanSpace ℝ E) e
  have horth (i j:Fin (Module.finrank ℝ U)):(∑ e,T i e*T j e)=if i=j then 1 else 0 := by
    have hh:=orthonormal_iff_ite.mp b.orthonormal i j
    change @inner ℝ (EuclideanSpace ℝ E) _ (b i) (b j) = _ at hh
    simpa [PiLp.inner_apply,T,mul_comm] using hh
  have hl (e:E) (c:Fin (Module.finrank ℝ U)→ℝ):
      2*(∑ i,c i*T i e)^2≤∑ f,(∑ i,c i*T i f)^2 := by
    let z:U:=∑ i,c i•b i
    have hz (f:E):(z:EuclideanSpace ℝ E) f=∑ i,c i*T i f := by
      simp [z,T]
    simpa only [hz] using h z e
  simpa using half_leverage_rank T horth hl

#print axioms half_leverage_subspace
end
end GillBell
