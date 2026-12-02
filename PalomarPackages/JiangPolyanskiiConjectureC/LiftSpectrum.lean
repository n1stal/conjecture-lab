module
public import LiftModel
public import CheegerAdjacency
public import EigenOrder
@[expose] public section
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace JiangPolyanskii
open Finset Matrix
open scoped BigOperators
noncomputable section
variable {N:ℕ} (σ:LiftSample N)

def blockVec (f:Vertex N→ℝ) (b:Bool) : BlockV N→ℝ :=
  fun w=>f ((b,w.1),w.2)

def crossEquiv : BlockV N≃BlockV N where
  toFun w := (w.1,crossPerm σ w.1 w.2)
  invFun w := (w.1,(crossPerm σ w.1).symm w.2)
  left_inv w := by simp
  right_inv w := by simp

lemma sum_blocks (g:Vertex N→ℝ) :
    ∑w:Vertex N,g w = (∑w:BlockV N, g ((false,w.1),w.2))+
      ∑w:BlockV N,g ((true,w.1),w.2) := by
  simp [Fintype.sum_prod_type, add_comm]

lemma cross_forward (w z:BlockV N):
    (liftGraph σ).Adj ((false,w.1),w.2) ((true,z.1),z.2) ↔ crossEquiv σ w=z := by
  rw [cross_adj_iff]
  simp [crossEquiv,Prod.ext_iff]

lemma cross_backward (w z:BlockV N):
    (liftGraph σ).Adj ((true,w.1),w.2) ((false,z.1),z.2) ↔ (crossEquiv σ).symm w=z := by
  rw [SimpleGraph.adj_comm,cross_forward]
  exact ⟨fun h=>by rw [←h,Equiv.symm_apply_apply], fun h=>by rw [←h,Equiv.apply_symm_apply]⟩

lemma mulVec_false (f:Vertex N→ℝ) (w:BlockV N) :
    ((liftGraph σ).adjMatrix ℝ *ᵥ f) ((false,w.1),w.2) =
      ((blockGraph σ false).adjMatrix ℝ *ᵥ blockVec f false) w +
        blockVec f true (crossEquiv σ w) := by
  unfold Matrix.mulVec dotProduct
  rw [sum_blocks]
  apply congrArg₂ (·+·)
  · apply sum_congr rfl;intro z _
    rfl
  · simp only [SimpleGraph.adjMatrix_apply, cross_forward, ite_mul, one_mul,zero_mul]
    rw [Finset.sum_ite_eq]
    simp [blockVec]

lemma mulVec_true (f:Vertex N→ℝ) (w:BlockV N) :
    ((liftGraph σ).adjMatrix ℝ *ᵥ f) ((true,w.1),w.2) =
      ((blockGraph σ true).adjMatrix ℝ *ᵥ blockVec f true) w +
        blockVec f false ((crossEquiv σ).symm w) := by
  unfold Matrix.mulVec dotProduct
  rw [sum_blocks,add_comm]
  apply congrArg₂ (·+·)
  · apply sum_congr rfl;intro z _
    rfl
  · simp only [SimpleGraph.adjMatrix_apply, cross_backward, ite_mul, one_mul,zero_mul]
    rw [Finset.sum_ite_eq]
    simp [blockVec]

lemma sum_block_mulVec (b:Bool) (f:BlockV N→ℝ):
    ∑w:BlockV N, ((blockGraph σ b).adjMatrix ℝ *ᵥ f) w =
      (if b then 2000 else 2001 : ℝ)*(∑w,f w) := by
  unfold Matrix.mulVec dotProduct
  rw [sum_comm,mul_sum]
  apply sum_congr rfl;intro z _
  simp only [←sum_mul]
  apply congrArg (fun x:ℝ=>x*f z)
  have h:∑w:BlockV N,(blockGraph σ b).adjMatrix ℝ w z =
      ∑w:BlockV N,if (blockGraph σ b).Adj z w then (1:ℝ) else 0 := by
    apply sum_congr rfl;intro w _
    simp only [SimpleGraph.adjMatrix_apply]
    by_cases ha:(blockGraph σ b).Adj w z
    · simp [ha,ha.symm]
    · have hb:¬(blockGraph σ b).Adj z w:=fun h=>ha h.symm
      simp [ha,hb]
  rw [h,Finset.sum_boole]
  rw [←SimpleGraph.neighborFinset_eq_filter,SimpleGraph.card_neighborFinset_eq_degree,block_degree]
  cases b <;> norm_num

lemma eig_sums (f:Vertex N→ℝ) (t:ℝ)
    (he:(liftGraph σ).adjMatrix ℝ *ᵥ f=t•f):
    let S:=∑w:BlockV N,blockVec f false w
    let T:=∑w:BlockV N,blockVec f true w
    (2001-t)*S+T=0 ∧ S+(2000-t)*T=0 := by
  dsimp
  have hF:∀w:BlockV N, ((blockGraph σ false).adjMatrix ℝ *ᵥ blockVec f false) w +
      blockVec f true (crossEquiv σ w)=t*blockVec f false w := by
    intro w; rw [←mulVec_false σ f w,he]; rfl
  have hT:∀w:BlockV N, ((blockGraph σ true).adjMatrix ℝ *ᵥ blockVec f true) w +
      blockVec f false ((crossEquiv σ).symm w)=t*blockVec f true w := by
    intro w; rw [←mulVec_true σ f w,he]; rfl
  have hFsum:=Finset.sum_congr (s₁:=univ) rfl (fun w (_:w∈univ)=>hF w)
  have hTsum:=Finset.sum_congr (s₁:=univ) rfl (fun w (_:w∈univ)=>hT w)
  rw [sum_add_distrib,←mul_sum,sum_block_mulVec] at hFsum hTsum
  rw [(crossEquiv σ).sum_comp] at hFsum
  rw [(crossEquiv σ).symm.sum_comp] at hTsum
  simp only [Bool.false_eq_true,ite_false,ite_true] at hFsum hTsum
  constructor <;> linarith

lemma vecNorm_blocks (f:Vertex N→ℝ):
    vecNorm f=vecNorm (blockVec f false)+vecNorm (blockVec f true) := by
  unfold vecNorm
  rw [sum_blocks]
  rfl

lemma adjForm_blocks (f:Vertex N→ℝ):
    adjForm (liftGraph σ) f ≤
      adjForm (blockGraph σ false) (blockVec f false)+
      adjForm (blockGraph σ true) (blockVec f true)+vecNorm f := by
  rw [adjForm_eq_dot,adjForm_eq_dot,adjForm_eq_dot,vecNorm_blocks]
  unfold dotProduct vecNorm
  rw [sum_blocks]
  simp_rw [mulVec_false,mulVec_true,mul_add,sum_add_distrib]
  change (∑w:BlockV N,blockVec f false w*((blockGraph σ false).adjMatrix ℝ *ᵥ blockVec f false) w) +
    (∑w:BlockV N,blockVec f false w*blockVec f true (crossEquiv σ w)) +
    ((∑w:BlockV N,blockVec f true w*((blockGraph σ true).adjMatrix ℝ *ᵥ blockVec f true) w) +
    ∑w:BlockV N,blockVec f true w*blockVec f false ((crossEquiv σ).symm w)) ≤ _
  have h1: (∑w:BlockV N,blockVec f false w*blockVec f true (crossEquiv σ w)) ≤
      ((∑w:BlockV N,(blockVec f false w)^2) + (∑w:BlockV N,(blockVec f true w)^2))/2 := by
    calc
      _ ≤ ∑w:BlockV N,((blockVec f false w)^2+(blockVec f true (crossEquiv σ w))^2)/2 := by
        apply sum_le_sum;intro w _
        nlinarith [sq_nonneg (blockVec f false w-blockVec f true (crossEquiv σ w))]
      _ = _ := by
        rw [←sum_div,sum_add_distrib]
        rw [(crossEquiv σ).sum_comp (fun w=>(blockVec f true w)^2)]
  have h2: (∑w:BlockV N,blockVec f true w*blockVec f false ((crossEquiv σ).symm w)) ≤
      ((∑w:BlockV N,(blockVec f false w)^2) + (∑w:BlockV N,(blockVec f true w)^2))/2 := by
    calc
      _ ≤ ∑w:BlockV N,((blockVec f false ((crossEquiv σ).symm w))^2+(blockVec f true w)^2)/2 := by
        apply sum_le_sum;intro w _
        nlinarith [sq_nonneg (blockVec f false ((crossEquiv σ).symm w)-blockVec f true w)]
      _ = _ := by
        rw [←sum_div,sum_add_distrib]
        rw [(crossEquiv σ).symm.sum_comp (fun w=>(blockVec f false w)^2)]
  linarith

lemma blockwise_bound (he:∀b,Expands (blockGraph σ b) 200)
    (f:Vertex N→ℝ)(hF:∑w:BlockV N,blockVec f false w=0)
    (hT:∑w:BlockV N,blockVec f true w=0):
    adjForm (liftGraph σ) f≤1993*vecNorm f:=by
  have h0:=cheeger_adjacency (blockGraph σ false) 2001 (by norm_num) (fun w=>by simpa using block_degree σ false w)
    200 (by norm_num) (he false) (blockVec f false) hF
  have h1:=cheeger_adjacency (blockGraph σ true) 2000 (by norm_num) (fun w=>by simpa using block_degree σ true w)
    200 (by norm_num) (he true) (blockVec f true) hT
  have h2:=adjForm_blocks σ f
  have h3:=vecNorm_blocks f
  have h4:0≤vecNorm (blockVec f false):=sum_nonneg fun _ _=>sq_nonneg _
  have h5:0≤vecNorm (blockVec f true):=sum_nonneg fun _ _=>sq_nonneg _
  norm_num at h0 h1
  linarith

#print axioms blockwise_bound
end
end JiangPolyanskii
