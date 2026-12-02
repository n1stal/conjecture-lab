module
public import LayeredHull
@[expose] public section
open Finset Set
namespace EhrhartCluster
variable {I F E:Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
def mixedHull (b:I→F)(C:I→Set E):Set (F×E):=
 convexHull ℝ (⋃i,({b i}:Set F)×ˢ(C i))
theorem mixedHull_fibre (b:I→F)(C:I→Set E)(hc:∀i,Convex ℝ (C i))(non:∀i,(C i).Nonempty)(y:F):
    {x| (y,x)∈mixedHull b C}=
    weightedSection {w:I→ℝ|w∈simplexWeights I ∧ (∑i,w i • b i)=y} C:=by
  classical
  unfold mixedHull
  rw [layered_hull _ (fun i=>(convex_singleton (b i)).prod (hc i))
    (fun i=>(Set.singleton_nonempty (b i)).prod (non i))]
  ext x;constructor
  · rintro ⟨w,hw,p,hp,h⟩
    have B(i:I):(p i).1=b i:=(hp i).1
    have H:=congrArg Prod.fst h
    have J:=congrArg Prod.snd h
    simp only [Prod.fst_sum,Prod.smul_fst,B] at H
    simp only [Prod.snd_sum,Prod.smul_snd] at J
    exact ⟨w,⟨hw,H.symm⟩,fun i=>(p i).2,fun i=>(hp i).2,J⟩
  · rintro ⟨w,hw,p,hp,h⟩
    refine ⟨w,hw.1,fun i=>(b i,p i),fun i=>⟨rfl,hp i⟩,?_⟩
    apply Prod.ext
    · simpa only [Prod.fst_sum,Prod.smul_fst] using hw.2.symm
    · simpa only [Prod.snd_sum,Prod.smul_snd] using h
open Metric in
theorem mixedHull_tracking (b:I→F)(C D:I→Set E)
    (hc:∀i,Convex ℝ (C i))(hd:∀i,Convex ℝ (D i))
    (nc:∀i,(C i).Nonempty)(nd:∀i,(D i).Nonempty)(ε:ℝ)(he:0≤ε)
    (cd:∀i,∀x∈C i,∃z∈D i,dist x z≤ε)(dc:∀i,∀z∈D i,∃x∈C i,dist z x≤ε)(y:F):
    hausdorffDist {x|(y,x)∈mixedHull b C} {x|(y,x)∈mixedHull b D}≤ε:=by
  rw [mixedHull_fibre b C hc nc,mixedHull_fibre b D hd nd]
  simpa only [one_mul] using weightedSection_hausdorff
    {w:I→ℝ|w∈simplexWeights I ∧ (∑i,w i • b i)=y}
    C D 1 ε zero_le_one he (fun w hw=>hw.1) cd dc
#print axioms mixedHull_tracking
#print axioms mixedHull_fibre
end EhrhartCluster
