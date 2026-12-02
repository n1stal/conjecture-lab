module
public import Repack
@[expose] public section
open Set Finset MeasureTheory EhrhartCluster
namespace BraunQuestion
variable {R:Type*} [Fintype R]
noncomputable def layerKeys (V:Finset ((R→ℤ)×(Unit→ℤ))):Finset (R→ℤ):=by
  classical
  exact V.image Prod.fst
noncomputable def layerPoints (V:Finset ((R→ℤ)×(Unit→ℤ)))(a:↥(layerKeys V)):Finset (Unit→ℤ):=by
  classical
  exact (V.filter fun x=>x.1=a.val).image Prod.snd
noncomputable def layerC (V:Finset ((R→ℤ)×(Unit→ℤ)))(a:↥(layerKeys V)):Set (Unit→ℝ):=
  convexHull ℝ (castZ '' (layerPoints V a:Set (Unit→ℤ)))
theorem layerPoints_mem (V:Finset ((R→ℤ)×(Unit→ℤ)))(a:↥(layerKeys V))(z:Unit→ℤ):
    z∈layerPoints V a ↔ (a.val,z)∈V:=by
  classical
  simp only [layerPoints,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨⟨p,q⟩,⟨h,hp⟩,hq⟩;change p=a.val at hp;change q=z at hq;simpa only [hp,hq] using h
  · intro h;exact ⟨(a.val,z),⟨h,rfl⟩,rfl⟩
theorem layerC_nonempty (V:Finset ((R→ℤ)×(Unit→ℤ)))(a:↥(layerKeys V)):
    (layerC V a).Nonempty:=by
  classical
  obtain ⟨⟨p,q⟩,hp,he⟩:=Finset.mem_image.mp a.property
  have hq:q∈layerPoints V a := (layerPoints_mem V a q).mpr (by simpa only [←he] using hp)
  exact ⟨castZ q,subset_convexHull ℝ _ ⟨q,hq,rfl⟩⟩
theorem layerC_compact (V:Finset ((R→ℤ)×(Unit→ℤ)))(a:↥(layerKeys V)):
    IsCompact (layerC V a) := ((layerPoints V a).finite_toSet.image _).isCompact_convexHull ℝ
theorem layerC_convex (V:Finset ((R→ℤ)×(Unit→ℤ)))(a:↥(layerKeys V)):
    Convex ℝ (layerC V a) := convex_convexHull ℝ _
theorem grouped_body (V:Finset ((R→ℤ)×(Unit→ℤ))):
    mixedHull (fun a:↥(layerKeys V)=>zcast a.val) (layerC V)=convexHull ℝ (zpair '' (V:Set ((R→ℤ)×(Unit→ℤ)))) := by
  classical
  apply subset_antisymm
  · apply convexHull_min _ (convex_convexHull ℝ _)
    intro p hp
    obtain ⟨a,ha⟩:=mem_iUnion.mp hp
    have ep:p=(zcast a.val,p.2):=Prod.ext ha.1 rfl
    rw [ep]
    let T:=convexHull ℝ (zpair '' (V:Set ((R→ℤ)×(Unit→ℤ))))
    have hc:Convex ℝ {y:Unit→ℝ|(zcast a.val,y)∈T}:=by
      apply convex_iff_segment_subset.mpr
      intro x hx y hy t ht
      obtain ⟨u,v,hu,hv,huv,rfl⟩:=ht
      change (zcast a.val,u • x+v • y)∈T
      have H:Convex ℝ T:=convex_convexHull ℝ _
      have H' := H hx hy hu hv huv
      change (u • zcast a.val+v • zcast a.val,u • x+v • y)∈T at H'
      rw [←add_smul,huv,one_smul] at H'
      exact H'
    apply (convexHull_min _ hc) ha.2
    rintro _ ⟨z,hz,rfl⟩
    exact subset_convexHull ℝ _ ⟨(a.val,z),(layerPoints_mem V a z).mp hz,rfl⟩
  · apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨⟨a,z⟩,hz,rfl⟩
    have ha:a∈layerKeys V:=Finset.mem_image.mpr ⟨(a,z),hz,rfl⟩
    let i:↥(layerKeys V):=⟨a,ha⟩
    apply subset_convexHull ℝ _
    refine mem_iUnion.mpr ⟨i,rfl,?_⟩
    exact subset_convexHull ℝ _ ⟨z,(layerPoints_mem V i z).mpr hz,rfl⟩
end BraunQuestion
