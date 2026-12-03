module
public import LeverageSubspace

@[expose] public section
namespace GillBell
open scoped BigOperators
noncomputable section
variable {A B OA OB : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [DecidableEq OA] [DecidableEq OB]

def positiveEdges (M:A→B→ℝ) : Finset (A×B) :=
  Finset.univ.filter (fun p=>0<M p.1 p.2)

def weightedGradient (M:A→B→ℝ) :
    ((A→ℝ)×(B→ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (positiveEdges M) :=
  let f : ((A→ℝ)×(B→ℝ)) →ₗ[ℝ] ((positiveEdges M)→ℝ) :=
    {toFun:=fun x e=>Real.sqrt (M e.val.1 e.val.2)*(x.1 e.val.1-x.2 e.val.2)
     map_add':=by intro x y;funext e;change _*(x.1 _+y.1 _-(x.2 _+y.2 _))=_;simp;ring
     map_smul':=by intro c x;funext e;change Real.sqrt (M e.val.1 e.val.2)*(c*x.1 e.val.1-c*x.2 e.val.2)=c*(Real.sqrt (M e.val.1 e.val.2)*(x.1 e.val.1-x.2 e.val.2));ring}
  ((WithLp.linearEquiv 2 ℝ ((positiveEdges M)→ℝ)).symm.toLinearMap).comp f

omit [DecidableEq A] [DecidableEq B] in theorem weightedGradient_apply (M:A→B→ℝ) (x:(A→ℝ)×(B→ℝ)) (e:positiveEdges M) :
    weightedGradient M x e=Real.sqrt (M e.val.1 e.val.2)*(x.1 e.val.1-x.2 e.val.2) := rfl

omit [DecidableEq A] [DecidableEq B] in theorem weightedGradient_energy (M:A→B→ℝ) (hm:∀ i j,0≤M i j) (x:(A→ℝ)×(B→ℝ)) :
    (∑ e:positiveEdges M,(weightedGradient M x e)^2)=lapQ M x.1 x.2 := by
  have ht (e:positiveEdges M): (weightedGradient M x e)^2=M e.val.1 e.val.2*(x.1 e.val.1-x.2 e.val.2)^2 := by
    rw [weightedGradient_apply,mul_pow,Real.sq_sqrt (hm _ _)]
  simp_rw [ht]
  rw [Finset.sum_coe_sort (positiveEdges M) (fun p:A×B=>M p.1 p.2*(x.1 p.1-x.2 p.2)^2)]
  unfold positiveEdges at *
  rw [Finset.sum_filter]
  have he (p:A×B): (if 0<M p.1 p.2 then M p.1 p.2*(x.1 p.1-x.2 p.2)^2 else 0)=M p.1 p.2*(x.1 p.1-x.2 p.2)^2 := by
    by_cases h:0<M p.1 p.2
    · simp [h]
    · have hz:M p.1 p.2=0:=le_antisymm (le_of_not_gt h) (hm _ _)
      simp [hz]
  simp_rw [he,Fintype.sum_prod_type,lapQ]

/-- Full actual graph edge-space rank obstruction. For the weighted
gradient map, whose kernel consists of potentials constant on connected
components, its rank is at most half the number of active interactions. -/
theorem no_advantage_graph_rank (W:A→B→OA→OB→ℝ) (L:ℝ)
    (hf:ProperFacet W L)
    (hno:∀ a₀ a₁ b₀ b₁ ε x y,0<ε → restrictedBornScore W a₀ a₁ b₀ b₁ ε x y≤L)
    (M:A→B→ℝ) (hm:∀ i j,0≤M i j)
    (hcap:∀ i j a a' b b',localCross W i j a a' b b'≤M i j)
    (hatt:∀ i j,0<M i j→∃ a a' b b',localCross W i j a a' b b'= -M i j) :
    2*Module.finrank ℝ (weightedGradient M).range≤(positiveEdges M).card := by
  have hb := half_leverage_subspace (weightedGradient M).range
  have hh : ∀ z:(weightedGradient M).range,∀ e:positiveEdges M,
      2*((z:EuclideanSpace ℝ (positiveEdges M)) e)^2≤∑ f,((z:EuclideanSpace ℝ (positiveEdges M)) f)^2 := by
    intro z e
    obtain ⟨x,hx⟩:=z.property
    have he:0<M e.val.1 e.val.2 := (Finset.mem_filter.mp e.property).2
    obtain ⟨a,a',b,b',hneg⟩:=hatt _ _ he
    have h:=no_advantage_facet_leverage W L hf hno M hcap e.val.1 e.val.2 a a' b b' hneg x.1 x.2
    change weightedGradient M x=(z:EuclideanSpace ℝ (positiveEdges M)) at hx
    rw [←hx,weightedGradient_energy M hm,weightedGradient_apply,mul_pow,Real.sq_sqrt (hm _ _)]
    linarith
  simpa using hb hh

#print axioms no_advantage_graph_rank
end
end GillBell
