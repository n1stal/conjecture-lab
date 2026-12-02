module
public import ModeledCounts
public import LayerBlaschke
@[expose] public section
open Set Filter Topology TopologicalSpace Metric
namespace EhrhartCluster
variable {E I:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
/-- Simultaneous compactness for finitely many moving real convex layers,
with actual ambient sets as inputs and a Hausdorff-tracking frame as output. -/
theorem extract_tracked_layers (K:Set E)(hK:IsCompact K)(D:ℕ→I→Set E)
    (dp:∀n i,IsCompact (D n i))(dv:∀n i,Convex ℝ (D n i))
    (nd:∀n i,(D n i).Nonempty)(dk:∀n i,D n i⊆K):
    ∃σ:ℕ→ℕ,StrictMono σ∧∃C:I→Set E,LayersTrack C (fun n=>D (σ n)) :=by
  classical
  let _:CompactSpace K:=isCompact_iff_compactSpace.mp hK
  let S(n:ℕ)(i:I):NonemptyCompacts K:=
    ⟨⟨Subtype.val ⁻¹' D n i,((dp n i).isClosed.preimage continuous_subtype_val).isCompact⟩,
      by obtain ⟨x,hx⟩:=nd n i;exact ⟨⟨x,dk n i hx⟩,hx⟩⟩
  have Eql(n:ℕ)(i:I):unlift (S n i)=D n i:=by
    ext x;constructor
    · rintro ⟨z,hz,rfl⟩;exact hz
    · intro hx;exact ⟨⟨x,dk n i hx⟩,hx,rfl⟩
  obtain ⟨σ,hm,C,hC,htr⟩:=layer_blaschke K hK S (fun n i=>by rw [Eql];exact dv n i)
  exact ⟨σ,hm,C,⟨fun i=>(hC i).2.1,fun i=>(hC i).2.2.1,fun i=>(hC i).1,fun n=>dp (σ n),fun n=>dv (σ n),fun n=>nd (σ n),by simpa only [Eql] using htr⟩⟩
#print axioms extract_tracked_layers
end EhrhartCluster
