module
public import NormalizedFrame
@[expose] public section
open Set Matrix Module Finset MeasureTheory Filter Topology
namespace EhrhartCluster
/-- A nonlimiting description: finitely many integer transverse layers, one
or more ordinary Euclidean fiber dimensions, and actual convex bodies. -/
structure MixedModel (d:ℕ) where
  r:ℕ
  J:Type
  cardJ:Fintype J
  posJ:Nonempty J
  dim:d=r+@Fintype.card J cardJ
  Y:Finset (Fin r→ℤ)
  C:↥Y→Set (J→ℝ)
  compact:∀i,IsCompact (C i)
  convex:∀i,Convex ℝ (C i)
  nonempty:∀i,(C i).Nonempty
  pos: let _:=cardJ; 0<volume.real (mixedHull (fun i:↥Y=>zcast i.val) C)
noncomputable def MixedModel.law {d:ℕ}(m:MixedModel d)(j:ℕ):ℝ:=
  let _:=m.cardJ
  explicitMixedLaw (fun i:↥m.Y=>i.val) m.C j
theorem normalized_subsequence_law {d:ℕ}(S:ℕ→Finset (ZVec d))(hz:∀n,0∈S n)
    (pos:∀n,0<volume.real (vertexHull (S n)))(grow:Tendsto (fun n=>volume.real (vertexHull (S n))) atTop atTop):
  ∃σ:ℕ→ℕ, StrictMono σ∧∃m:MixedModel d,∀j,Tendsto (fun n=>standardHStar (vertexHull (S (σ n))) j) atTop (𝓝 (m.law j)):=by
  classical
  choose A U frm using fun n=>normalize_vertices (S n) (hz n) (pos n)
  obtain ⟨σ,ss,M,r,s,fn,fs,F⟩:=extract_grid_frame A (fun n=>(frm n).1) (frames_det_grow S A U frm grow)
  let _:Nonempty (freeIndex s):=fn
  let (n:ℕ):Fintype (grids (A ∘ σ) n):=fs n
  obtain ⟨N,hN⟩:=eventually_atTop.mp F.contains
  let t:=fun n:ℕ=>n+N
  let τ:=σ ∘ t
  have st:StrictMono t:=fun i j h=>Nat.add_lt_add_right h N
  let W:=fun n=>adaptEquiv s '' U (τ n)
  let K:=adaptEquiv s '' normCube d
  have cp:IsCompact K:=(normCube_compact d).image (adaptEquiv s).toLinearMap.continuous_of_finiteDimensional
  have wk(n:ℕ):W n⊆K:=Set.image_mono (frm _).2.2.1
  have base(n:ℕ)(p)(hp:p∈W n):∃a:Fin r→ℤ,zcast a=p.1:=by
    obtain ⟨x,hx,rfl⟩:=hp
    exact adapt_lattice_base s x (hN (t n) (by dsimp [t];omega) ((frm (τ n)).2.2.2.2.1 x hx))
  obtain ⟨ρ,sm,Y,C,D,L,equal⟩:=extract_bounded_clouds W (fun n=>(frm _).2.1.image _) K cp wk base
  let b:=fun i:↥Y=>i.val
  let _:Measure.IsAddHaarMeasure (volume:Measure ((Fin r→ℝ)×(freeIndex s→ℝ))):=by
    rw [Measure.volume_eq_prod];infer_instance
  have floor(n:ℕ):(Nat.card (baseLayers s):ℝ)*volume.real (refSimplex d)≤volume.real (mixedHull (fun i=>zcast (b i)) (D n)):=by
    rw [←equal n];exact adapted_volume_floor _ _ _ (frm _)
  have bn:(0:ℝ)<Nat.card (baseLayers s):=by exact_mod_cast Nat.card_pos
  have vp:0<volume.real (mixedHull (fun i=>zcast (b i)) C):=
    lt_of_lt_of_le (mul_pos bn (refSimplex_pos d))
      (ge_of_tendsto (L.hull_volume (fun i=>zcast (b i))) (Eventually.of_forall floor))
  let m:MixedModel d:=⟨r,freeIndex s,inferInstance,fn,by simpa using frame_dimension s,Y,C,L.cp,L.cv,L.non,vp⟩
  let η:=t ∘ ρ
  have se:StrictMono η:=st.comp sm
  let A':=(A ∘ σ) ∘ η
  let (n:ℕ):Fintype (grids A' n):=fs (η n)
  have F':GridFrame s A':=F.subsequence η se.tendsto_atTop
  refine ⟨σ ∘ η,ss.comp se,m,?_⟩
  intro j
  apply (modeled_hstar_limit s A' F' b C D L vp j).congr'
  filter_upwards with n
  rw [←equal n]
  exact congrArg (fun P=>standardHStar P j) (adapted_shape (s:=s) _ _ _ (frm _))
#print axioms normalized_subsequence_law
end EhrhartCluster
