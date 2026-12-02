module
public import RoundedSliceLimit
public import Mathlib.SetTheory.Cardinal.Finite
@[expose] public section
open Set Filter MeasureTheory Metric Topology Finset
open scoped Pointwise
namespace EhrhartCluster
variable {I R J:Type*} [Fintype I] [Fintype R] [Fintype J]
def zcast (z:R→ℤ):R→ℝ:=fun j=>(z j:ℝ)
theorem cast_preimage_finite (C:Set (R→ℝ))(cp:IsCompact C):(zcast ⁻¹' C).Finite:=by
  refine (integer_floor_image_finite 1 C cp).subset ?_
  intro z hz
  exact ⟨zcast z,hz,by ext j;simp [gridFloor,zcast]⟩
omit [Fintype I] in
theorem mixed_fst_mem {F E:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (b:I→F)(C:I→Set E)(p:F×E)(h:p∈mixedHull b C):
    p.1∈convexHull ℝ (Set.range b):=by
  have H:=convexHull_min (t:=Prod.fst ⁻¹' convexHull ℝ (Set.range b)) (s:=⋃i,({b i}:Set F)×ˢ(C i))
    (𝕜:=ℝ) (by rintro x hx;obtain ⟨i,hi⟩:=mem_iUnion.mp hx; exact subset_convexHull ℝ _ ⟨i,hi.1.symm⟩)
    ((convex_convexHull ℝ _).linear_preimage (LinearMap.fst ℝ F E))
  exact H h
noncomputable def baseIndices (b:I→R→ℤ)(m:ℝ):Finset (R→ℤ):=
  (cast_preimage_finite (convexHull ℝ (Set.range fun i=>m • zcast (b i)))
    ((Set.finite_range _).isCompact_convexHull ℝ)).toFinset
theorem in_base (b:I→R→ℤ)(m:ℝ)(C:I→Set (J→ℝ))(p:(R→ℤ)×(J→ℝ))
    (h:(zcast p.1,p.2)∈m • mixedHull (fun i=>zcast (b i)) C):
    p.1∈baseIndices b m:=by
  rw [mixed_dilation] at h
  simp only [baseIndices,Set.Finite.mem_toFinset,Set.mem_preimage]
  exact mixed_fst_mem _ _ _ h
omit [Fintype R] in
theorem count_decompose (T:Finset (R→ℤ))(S:Set ((R→ℝ)×(J→ℝ)))(q:ℕ)(hq:0<q)
    (base:∀a z,(zcast a,gridLift q z)∈S→a∈T)
    (cp:∀a∈T,IsCompact {x:J→ℝ|(zcast a,x)∈S}):
    Nat.card {p:(R→ℤ)×(J→ℤ) //(zcast p.1,gridLift q p.2)∈S}=
      ∑a∈T,Nat.card {z:J→ℤ //(zcast a,gridLift q z)∈S}:=by
  classical
  let Z:=fun a:↥T=>{z:J→ℤ //(zcast a.val,gridLift q z)∈S}
  let (a:↥T):Finite (Z a):=by
    let C:={x:J→ℝ|(zcast a.val,x)∈S}
    have zz:(gridLift q ⁻¹' C).Finite:=(integer_floor_image_finite q C (cp a.val a.property)).subset
      (fun z hz=>⟨gridLift q z,hz,floor_lift q hq z⟩)
    exact zz.to_subtype
  let e:{p:(R→ℤ)×(J→ℤ) //(zcast p.1,gridLift q p.2)∈S}≃Sigma Z:=
    { toFun:=fun p=>⟨⟨p.val.1,base _ _ p.property⟩,⟨p.val.2,p.property⟩⟩
      invFun:=fun p=>⟨(p.1.val,p.2.val),p.2.property⟩
      left_inv:=fun _=>rfl
      right_inv:=fun p=>by rcases p with ⟨⟨a,ha⟩,⟨z,hz⟩⟩;rfl }
  rw [Nat.card_congr e,Nat.card_sigma]
  exact Finset.sum_coe_sort T (fun a=>Nat.card {z:J→ℤ //(zcast a,gridLift q z)∈S})
#print axioms count_decompose
end EhrhartCluster
