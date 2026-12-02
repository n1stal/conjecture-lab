module
public import EdgeOrientation
public import LiftDegree
public import CheegerAdjacency
public import EigenOrder
@[expose] public section
open Finset Matrix
open scoped BigOperators
namespace JiangPolyanskii
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {W:Type*} [Fintype W] [DecidableEq W]
variable (H:SimpleGraph W) [DecidableRel H.Adj]
variable (key:W→ℕ)

def otherEnd (out:EPair H key→W)(e:EPair H key):W :=
  if out e=e.val.1 then e.val.2 else e.val.1

lemma out_other_adj (out:EPair H key→W)
    (ho:∀e,out e∈endpoints H key e) (e:EPair H key) :
    H.Adj (out e) (otherEnd H key out e) := by
  have hh:=edgePair_adj H key e
  have he:out e=e.val.1∨out e=e.val.2:=by simpa [endpoints] using ho e
  unfold otherEnd
  split
  · rename_i h; simpa [h] using hh
  · rename_i h; simpa [he.resolve_left h] using hh.symm

lemma out_other_product (out:EPair H key→W)
    (ho:∀e,out e∈endpoints H key e) (e:EPair H key) (x:W→ℝ) :
    x (out e)*x (otherEnd H key out e)=x e.val.1*x e.val.2 := by
  have he:out e=e.val.1∨out e=e.val.2:=by simpa [endpoints] using ho e
  unfold otherEnd
  split
  · rename_i h; rw [h]
  · rename_i h; rw [he.resolve_left h,mul_comm]

omit [DecidableEq W] in
lemma oriented_adjForm (hkey:∀u v,H.Adj u v→key u≠key v)(x:W→ℝ):
    adjForm H x=∑ e:EPair H key, 2*x e.val.1*x e.val.2 := by
  classical
  unfold adjForm
  rw [←Fintype.sum_prod_type (f:=fun p:W×W=>if H.Adj p.1 p.2 then x p.1*x p.2 else 0)]
  have heq (p:W×W):
      (if H.Adj p.1 p.2 then x p.1*x p.2 else 0)=
      (if H.Adj p.1 p.2∧key p.1<key p.2 then x p.1*x p.2 else 0)+
      (if H.Adj p.1 p.2∧key p.2<key p.1 then x p.1*x p.2 else 0):=by
    by_cases ha:H.Adj p.1 p.2
    · rcases lt_or_gt_of_ne (hkey _ _ ha) with h|h
      · simp [ha,h,not_lt_of_gt h]
      · simp [ha,h,not_lt_of_gt h]
    · simp [ha]
  simp_rw [heq,sum_add_distrib]
  have hswap:
      (∑ p:W×W,if H.Adj p.1 p.2∧key p.2<key p.1 then x p.1*x p.2 else 0)=
      ∑ p:W×W,if H.Adj p.1 p.2∧key p.1<key p.2 then x p.1*x p.2 else 0:=by
    apply Fintype.sum_equiv (Equiv.prodComm W W)
    intro p
    change (if H.Adj p.1 p.2∧key p.2<key p.1 then x p.1*x p.2 else 0)=
       (if H.Adj p.2 p.1∧key p.2<key p.1 then x p.2*x p.1 else 0)
    by_cases ha:H.Adj p.1 p.2
    · simp [ha,ha.symm,mul_comm]
    · have hb:¬H.Adj p.2 p.1:=fun h=>ha h.symm
      simp [ha,hb]
  rw [hswap]
  have hsum:
      (∑ p:W×W,if H.Adj p.1 p.2∧key p.1<key p.2 then x p.1*x p.2 else 0)=
        ∑e:EPair H key,x e.val.1*x e.val.2 :=by
    rw [←sum_filter,←univ_product_univ]
    change (∑ p∈edgePairs H key,x p.1*x p.2)=∑ e∈(edgePairs H key).attach,x e.val.1*x e.val.2
    exact (sum_attach (edgePairs H key) (fun p:W×W=>x p.1*x p.2)).symm
  rw [hsum,←sum_add_distrib]
  apply sum_congr rfl
  intro e _
  ring

omit [DecidableEq W] in
lemma deg_bound_of_contained {N:ℕ}(σ:LiftSample N)
    (f:W↪Vertex N)(hf:∀u v,H.Adj u v→(liftGraph σ).Adj (f u) (f v))(w:W):
    H.degree w≤2002 := by
  have hi:=Fintype.card_le_of_injective
    (fun y:{y:W // H.Adj w y} => (⟨f y.val,hf _ _ y.property⟩:{v:Vertex N // (liftGraph σ).Adj (f w) v}))
    (fun _ _ he=>Subtype.ext (f.injective (congrArg (fun x:{v:Vertex N // (liftGraph σ).Adj (f w) v}=>x.val) he)))
  rw [←SimpleGraph.card_neighborSet_eq_degree]
  apply hi.trans
  change Fintype.card ((liftGraph σ).neighborSet (f w)) ≤ 2002
  rw [SimpleGraph.card_neighborSet_eq_degree]
  exact lift_degree_le σ (f w)

lemma out_sum_le (out:EPair H key→W)(hinj:Function.Injective out)(x:W→ℝ):
    ∑e:EPair H key,(x (out e))^2≤vecNorm x :=by
  classical
  rw [←sum_image (f:=fun w=>(x w)^2) (fun _ _ _ _ he=>hinj he)]
  unfold vecNorm
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>sq_nonneg _)

lemma other_sum_le (out:EPair H key→W)(hinj:Function.Injective out)
    (ho:∀e,out e∈endpoints H key e)(d:ℕ)(hd:∀v:W,H.degree v≤d)(x:W→ℝ):
    ∑e:EPair H key,(x (otherEnd H key out e))^2≤(d:ℝ)*vecNorm x := by
  classical
  let T:=univ.image (fun e:EPair H key=>(out e,otherEnd H key out e))
  have hT:T⊆(univ:Finset (W×W)).filter (fun p=>H.Adj p.1 p.2) :=by
    intro p hp
    obtain ⟨e,_,rfl⟩:=mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _,out_other_adj H key out ho e⟩
  calc
    _ = ∑ p∈T,(x p.2)^2 := by
      unfold T
      rw [sum_image]
      intro a _ b _ h
      exact hinj (congrArg Prod.fst h)
    _ ≤ ∑ p∈(univ:Finset (W×W)).filter (fun p=>H.Adj p.1 p.2),(x p.2)^2 :=
      sum_le_sum_of_subset_of_nonneg hT (fun _ _ _=>sq_nonneg _)
    _ = ∑ u:W,∑v:W,if H.Adj u v then (x v)^2 else 0 := by
      rw [sum_filter,Fintype.sum_prod_type]
    _ ≤ _ :=by
      rw [sum_comm]
      unfold vecNorm
      rw [mul_sum]
      apply sum_le_sum
      intro u _
      simp_rw [H.adj_comm]
      rw [←sum_filter,←SimpleGraph.neighborFinset_eq_filter]
      simp only [sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd u) (sq_nonneg _)

theorem pseudoforest_adjacency (hkey:∀u v,H.Adj u v→key u≠key v)
    (out:EPair H key→W)(hinj:Function.Injective out)(ho:∀e,out e∈endpoints H key e)
    (hD:∀v:W,H.degree v≤2002)(x:W→ℝ):
    adjForm H x≤100*vecNorm x:= by
  rw [oriented_adjForm H key hkey]
  have hnon:0≤vecNorm x:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  calc
    _ ≤ ∑e:EPair H key,(50*(x (out e))^2+(x (otherEnd H key out e))^2/50) :=by
      apply sum_le_sum
      intro e _
      have hp:=out_other_product H key out ho e x
      have hs:=sq_nonneg (50*x (out e)-x (otherEnd H key out e))
      nlinarith only [hp,hs]
    _ = 50*(∑e:EPair H key,(x (out e))^2)+(∑e:EPair H key,(x (otherEnd H key out e))^2)/50 :=by
      simp_rw [sum_add_distrib,←mul_sum,div_eq_mul_inv,←sum_mul]
    _ ≤ _ :=by
      have hu:=out_sum_le H key out hinj x
      have hv:=other_sum_le H key out hinj ho 2002 hD x
      norm_num only [Nat.cast_ofNat] at hv
      linarith only [hu,hv,hnon]

theorem small_contained_radius_le {N K:ℕ}(σ:LiftSample N)(hs:LocallySparse σ K)
    (hW:Fintype.card W≤K)(hc:contained H (liftGraph σ)) :
    ∀ j,graphEig H j≤100 :=by
  obtain ⟨f,hf⟩:=hc
  let key':W→ℕ:=fun w=>baseCode (f w).1
  have hkey:∀u v,H.Adj u v→key' u≠key' v:=by
    intro u v ha he
    exact baseAdj_ne (hf u v ha).choose (baseCode_injective he)
  obtain ⟨out,hinj,ho⟩:=sparse_orientation H σ hs hW f hf
  have hD:∀v:W,H.degree v≤2002:=deg_bound_of_contained H σ f hf
  intro j
  let x:W→ℝ:=graphEigenBasis H j
  have hn:x≠0:=graphEigenBasis_nonzero H j
  have hE:=graphEigenBasis_eig H j
  have hpos:0<vecNorm x :=by
    unfold vecNorm
    have hne:∃w,x w≠0:=by
      by_contra h
      push Not at h
      apply hn
      funext w; exact h w
    obtain ⟨w,hw⟩:=hne
    exact Finset.sum_pos' (fun _ _=>sq_nonneg _) ⟨w,mem_univ _,by positivity⟩
  have hbound:=pseudoforest_adjacency H key' hkey out hinj ho hD x
  rw [adjForm_eq_dot,show H.adjMatrix ℝ *ᵥ x=graphEig H j • x from hE] at hbound
  have hdot:x ⬝ᵥ (graphEig H j • x)=graphEig H j*vecNorm x:=by
    unfold dotProduct vecNorm
    rw [mul_sum]
    apply sum_congr rfl
    intro u _
    simp
    ring
  rw [hdot] at hbound
  exact le_of_mul_le_mul_right hbound hpos

#print axioms small_contained_radius_le
end
end JiangPolyanskii
