module
public import ExtractLayers
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Order.OrderIsoNat
@[expose] public section
open Set Filter Topology TopologicalSpace Metric
namespace EhrhartCluster
variable {R J:Type*} [Fintype R] [Fintype J]
/-- Uniformly bounded finite point sets in discrete-by-Euclidean space admit
a fixed transverse support and compactly convergent convexified layers. -/
theorem extract_bounded_clouds (W:ℕ→Set ((R→ℝ)×(J→ℝ))) (wf:∀n,(W n).Finite)
  (K:Set ((R→ℝ)×(J→ℝ)))(cp:IsCompact K)(wk:∀n,W n⊆K)
  (integral:∀n,∀p∈W n,∃a:R→ℤ,zcast a=p.1):
  ∃σ:ℕ→ℕ, StrictMono σ∧∃Y:Finset (R→ℤ),∃C:↥Y→Set (J→ℝ),∃D:ℕ→↥Y→Set (J→ℝ),
    LayersTrack C D ∧ ∀n,convexHull ℝ (W (σ n))=mixedHull (fun i:↥Y=>zcast i.val) (D n):=by
  classical
  let T:Finset (R→ℤ):=(cast_preimage_finite (Prod.fst '' K) (cp.image continuous_fst)).toFinset
  let F(n:ℕ):Finset (R→ℤ):=T.filter fun a=>∃x,(zcast a,x)∈W n
  let f(n:ℕ):↥T.powerset:=⟨F n,Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  obtain ⟨y,hy⟩:=Finite.exists_infinite_fiber f
  let Q:=f ⁻¹' ({y}:Set _)
  let _ : Infinite Q:=hy
  let τ:ℕ→ℕ:=fun n=>(Nat.Subtype.orderIsoOfNat (s:=Q) n).val
  have st:StrictMono τ:=fun _ _ h=>(Nat.Subtype.orderIsoOfNat (s:=Q)).strictMono h
  have fy(n:ℕ):F (τ n)=y.val:=congrArg Subtype.val (show f (τ n)=y from (Nat.Subtype.orderIsoOfNat (s:=Q) n).property)
  let Y:=y.val
  let raw(n:ℕ)(i:↥Y):Set (J→ℝ):={x|(zcast i.val,x)∈W (τ n)}
  have rf(n:ℕ)(i:↥Y):(raw n i).Finite:=((wf (τ n)).image Prod.snd).subset (fun x hx=>⟨_,hx,rfl⟩)
  have rn(n:ℕ)(i:↥Y):(raw n i).Nonempty:=by
    have mem:i.val∈F (τ n):=(fy n).symm ▸ i.property
    exact (Finset.mem_filter.mp mem).2
  obtain ⟨radius,bdd⟩:=(cp.image continuous_snd).isBounded.subset_closedBall (0:J→ℝ)
  let D(n:ℕ)(i:↥Y):=convexHull ℝ (raw n i)
  have rd(n:ℕ)(i:↥Y): D n i⊆closedBall (0:J→ℝ) radius:=
    convexHull_min (fun x hx=>bdd ⟨_,wk _ hx,rfl⟩) (convex_closedBall _ _)
  obtain ⟨ρ,sm,C,L⟩:=extract_tracked_layers (closedBall (0:J→ℝ) radius) (isCompact_closedBall _ _)
    D (fun n i=>(rf n i).isCompact_convexHull ℝ) (fun n i=>convex_convexHull ℝ _) (fun n i=>(rn n i).mono (subset_convexHull ℝ _)) rd
  refine ⟨τ ∘ ρ,st.comp sm,Y,C,(fun n=>D (ρ n)),L,?_⟩
  intro n
  change convexHull ℝ (W (τ (ρ n)))=_
  unfold mixedHull
  have decomp:W (τ (ρ n))=⋃i:↥Y,({zcast i.val}:Set (R→ℝ))×ˢ(raw (ρ n) i):=by
    ext p;constructor
    · intro hp
      obtain ⟨a,ha⟩:=integral _ p hp
      have at':a∈T:=by
        change a∈(cast_preimage_finite (Prod.fst '' K) (cp.image continuous_fst)).toFinset
        rw [Set.Finite.mem_toFinset]
        exact ⟨p,wk _ hp,ha.symm⟩
      have ay:a∈Y:=by rw [show Y=F (τ (ρ n)) from (fy _).symm];exact Finset.mem_filter.mpr ⟨at',p.2,by simpa only [ha] using hp⟩
      exact mem_iUnion.mpr ⟨⟨a,ay⟩,ha.symm,by change (zcast a,p.2)∈W (τ (ρ n));simpa only [ha] using hp⟩
    · intro hp
      obtain ⟨i,hi⟩:=mem_iUnion.mp hp
      have e:p.1=zcast i.val:=hi.1
      simpa only [←e] using (show (zcast i.val,p.2)∈W (τ (ρ n)) from hi.2)
  rw [decomp]
  let V:=fun i:↥Y=>({zcast i.val}:Set (R→ℝ))×ˢ(raw (ρ n) i)
  have eq(i:↥Y):({zcast i.val}:Set (R→ℝ))×ˢD (ρ n) i=convexHull ℝ (V i):=by simp [D,V,convexHull_prod]
  simp only [eq]
  apply le_antisymm
  · exact convexHull_mono (iUnion_mono (fun i=>subset_convexHull ℝ (V i)))
  · exact convexHull_min (iUnion_subset (fun i=>convexHull_mono (subset_iUnion V i))) (convex_convexHull ℝ _)
#print axioms extract_bounded_clouds
end EhrhartCluster
