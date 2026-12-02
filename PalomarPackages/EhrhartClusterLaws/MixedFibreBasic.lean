module
public import MixedHullSection
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Convex.Topology
@[expose] public section
open Set Finset Metric
open scoped Pointwise
namespace EhrhartCluster
variable {I F E:Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem weightedSection_compact (W:Set (I→ℝ))(C:I→Set E)(cw:IsCompact W)(cc:∀i,IsCompact (C i)):
    IsCompact (weightedSection W C):=by
  let f:((I→ℝ)×(I→E))→E:=fun p=>∑i,p.1 i • p.2 i
  have E:weightedSection W C=f '' (W ×ˢ Set.pi Set.univ C):=by
    ext x;constructor
    · rintro ⟨w,hw,p,hp,rfl⟩
      exact ⟨(w,p),⟨hw,fun i _=>hp i⟩,rfl⟩
    · rintro ⟨⟨w,p⟩,⟨hw,hp⟩,rfl⟩
      exact ⟨w,hw,p,fun i=>hp i (Set.mem_univ _),rfl⟩
  rw [E]
  have pp:IsCompact (Set.pi Set.univ C):=by
    rw [show Set.pi Set.univ C={x|∀i,x i∈C i} by ext x;simp]
    exact isCompact_pi_infinite cc
  apply (cw.prod pp).image
  dsimp [f]
  fun_prop
theorem mixed_fibre_compact (b:I→F)(C:I→Set E)(cp:∀i,IsCompact (C i))
    (cv:∀i,Convex ℝ (C i))(non:∀i,(C i).Nonempty)(y:F):
    IsCompact {x|(y,x)∈mixedHull b C}:=by
  rw [mixedHull_fibre b C cv non]
  apply weightedSection_compact _ _ _ cp
  have c:IsCompact (simplexWeights I):=by
    apply isCompact_Icc.of_isClosed_subset (s:=Set.Icc (0:I→ℝ) 1)
    · have aa:IsClosed {w:I→ℝ|∀i,0≤w i}:=by
        rw [show {w:I→ℝ|∀i,0≤w i}=⋂i:I,{w:I→ℝ|0≤w i} by ext;simp]
        exact isClosed_iInter fun i=>isClosed_le continuous_const (continuous_apply i)
      have bb:IsClosed {w:I→ℝ|∑i,w i=1}:=isClosed_eq (by fun_prop) continuous_const
      exact aa.inter bb
    · intro w hw
      exact ⟨hw.1,fun i=>(Finset.single_le_sum (f:=w) (fun j _=>hw.1 j) (Finset.mem_univ i)).trans_eq hw.2⟩
  exact c.inter_right (isClosed_eq (by fun_prop) continuous_const)
omit [Fintype I] in
theorem mixed_fibre_convex (b:I→F)(C:I→Set E)(y:F):Convex ℝ {x|(y,x)∈mixedHull b C}:=by
  intro x hx z hz a b' ha hb hsum
  have M:=convex_convexHull ℝ (⋃i,({b i}:Set F)×ˢ(C i)) (x:=(y,x)) (y:=(y,z)) hx hz ha hb hsum
  change (y,a • x+b' • z)∈mixedHull b C
  have eq:a • (y,x)+b' • (y,z)=(y,a • x+b' • z):=Prod.ext (by simp [←add_smul,hsum]) rfl
  rw [eq] at M;exact M
omit [Fintype I] in
theorem mixed_dilation (b:I→F)(C:I→Set E)(m:ℝ):
    m • mixedHull b C=mixedHull (fun i=>m • b i) (fun i=>m • C i):=by
  unfold mixedHull
  rw [←convexHull_smul]
  congr 1
  ext p
  constructor
  · rintro ⟨⟨x,z⟩,h,rfl⟩
    obtain ⟨i,hi⟩:=mem_iUnion.mp h
    obtain ⟨hx,hz⟩:=hi
    change x=b i at hx
    subst x
    exact mem_iUnion.mpr ⟨i,rfl,⟨z,hz,rfl⟩⟩
  · intro h
    obtain ⟨i,hi⟩:=mem_iUnion.mp h
    obtain ⟨hx,z,hz,he⟩:=hi
    exact ⟨(b i,z),mem_iUnion.mpr ⟨i,rfl,hz⟩,Prod.ext hx.symm he⟩
#print axioms mixed_fibre_compact
#print axioms mixed_dilation
end EhrhartCluster
