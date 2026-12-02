module
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Sequences
public import MixedHullSection
public import Mathlib.Tactic.Linarith
@[expose] public section
open Set Filter Topology TopologicalSpace Metric
namespace EhrhartCluster
variable {E I:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
theorem tracked_limit_convex (C:Set E)(S:ℕ→Set E)(closed:IsClosed C)(cv:∀n,Convex ℝ (S n))
    (near:∀ε:ℝ,0<ε→∀ᶠ n in atTop,(∀x∈S n,∃y∈C,dist x y≤ε)∧
      (∀y∈C,∃x∈S n,dist y x≤ε)):Convex ℝ C:=by
  intro x hx y hy a b ha hb hab
  rw [←closed.closure_eq,Metric.mem_closure_iff]
  intro ε he
  obtain ⟨n,hs⟩:=(near (ε/3) (by linarith)).exists
  obtain ⟨p,hp,px⟩:=hs.2 x hx
  obtain ⟨q,hq,qy⟩:=hs.2 y hy
  obtain ⟨z,hz,dz⟩:=hs.1 _ (cv n hp hq ha hb hab)
  refine ⟨z,hz,?_⟩
  have bound:dist (a • x+b • y) (a • p+b • q)≤ε/3:=by
    calc
      _≤dist (a • x) (a • p)+dist (b • y) (b • q):=dist_add_add_le _ _ _ _
      _=a*dist x p+b*dist y q:=by
        simp only [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
      _≤a*(ε/3)+b*(ε/3):=add_le_add (mul_le_mul_of_nonneg_left px ha) (mul_le_mul_of_nonneg_left qy hb)
      _=ε/3:=by rw [←add_mul,hab,one_mul]
  exact (dist_triangle _ (a • p+b • q) _).trans_lt (by linarith)
def unlift {K:Set E}(S:NonemptyCompacts K):Set E:=Subtype.val '' (S:Set K)
theorem layer_blaschke (K:Set E)(hK:IsCompact K)(S:ℕ→I→NonemptyCompacts K)
    (cv:∀n i,Convex ℝ (unlift (S n i))):
    ∃σ:ℕ→ℕ, StrictMono σ ∧ ∃C:I→Set E,
      (∀i,(C i).Nonempty ∧ IsCompact (C i) ∧ Convex ℝ (C i) ∧ C i⊆K) ∧
      ∀ε:ℝ,0<ε→∀ᶠn in atTop,∀i,
        (∀x∈unlift (S (σ n) i),∃y∈C i,dist x y≤ε)∧
        (∀y∈C i,∃x∈unlift (S (σ n) i),dist y x≤ε):=by
  classical
  let _:CompactSpace K:=isCompact_iff_compactSpace.mp hK
  obtain ⟨L,σ,hσ,hlim⟩:=SeqCompactSpace.tendsto_subseq S
  have one(i:I)(ε:ℝ)(he:0<ε):∀ᶠn in atTop,
      (∀x∈unlift (S (σ n) i),∃y∈unlift (L i),dist x y≤ε)∧
      (∀y∈unlift (L i),∃x∈unlift (S (σ n) i),dist y x≤ε):=by
    have H:=Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp hlim i) ε he
    filter_upwards [H] with n hn
    let A:=S (σ n) i
    let D:=L i
    have hd:hausdorffDist (A:Set K) D<ε:=hn
    have fin:=hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty D.nonempty A.isCompact.isBounded D.isCompact.isBounded
    constructor
    · rintro x ⟨p,hp,rfl⟩
      obtain ⟨q,hq,ds⟩:=exists_dist_lt_of_hausdorffDist_lt hp hd fin
      exact ⟨q.val,⟨q,hq,rfl⟩,ds.le⟩
    · rintro y ⟨q,hq,rfl⟩
      obtain ⟨p,hp,ds⟩:=exists_dist_lt_of_hausdorffDist_lt' hq hd fin
      exact ⟨p.val,⟨p,hp,rfl⟩,by simpa only [Subtype.dist_eq,dist_comm p.val q.val] using ds.le⟩
  refine ⟨σ,hσ,fun i=>unlift (L i),?_,?_⟩
  · intro i
    have cp:IsCompact (unlift (L i)):=(L i).isCompact.image continuous_subtype_val
    exact ⟨(L i).nonempty.image _,cp,tracked_limit_convex _ _ cp.isClosed (fun n=>cv (σ n) i) (one i),
      fun _ h=>by obtain ⟨x,_,rfl⟩:=h;exact x.property⟩
  · intro ε he
    exact eventually_all.mpr fun i=>one i ε he
#print axioms layer_blaschke
end EhrhartCluster
