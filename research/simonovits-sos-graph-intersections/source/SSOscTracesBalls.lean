module
public import SSOscBase
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

lemma osc_ball_graph_mono {n:ℕ} {G R:Graph n} (h:G⊆R) (x:Vtx n) (q:ℕ) :
    oball G x q⊆oball R x q := by
  induction q with
  | zero => exact Subset.rfl
  | succ q ih =>
    apply union_subset_union ih
    intro y hy
    obtain ⟨z,hz,hzy⟩:=mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨z,ih hz,neighbors_mono h z hzy⟩

lemma osc_ball_radius_mono {n:ℕ} (G:Graph n) (x:Vtx n) {q r:ℕ} (h:q≤r) :
    oball G x q⊆oball G x r := by
  induction h with
  | refl => exact Subset.rfl
  | step h ih => exact ih.trans (Finset.subset_union_left)

lemma osc_ball_card {n:ℕ} {G:Graph n} (h:DegThree G) (x:Vtx n) (r:ℕ) :
    (oball G x r).card≤4^r := by
  induction r with
  | zero => simp [oball]
  | succ r ih =>
    let A:=oball G x r
    have hb: (A.biUnion (neighbors G)).card≤A.card*3 :=
      card_biUnion_le_card_mul A (neighbors G) 3 (fun a _=>h a)
    have hu:=card_union_le A (A.biUnion (neighbors G))
    change (A∪A.biUnion (neighbors G)).card≤4^(r+1)
    rw [pow_succ]
    change A.card≤4^r at ih
    omega

def oscNeighborhood {n:ℕ} (R:Graph n) (K:ℕ) (p:Vtx n×Vtx n) : Finset (Vtx n) :=
  oball R p.1 (2*K) ∪ oball R p.2 (2*K)

def oscTraceSpace {n:ℕ} (R:Graph n) (K:ℕ) : Finset (Graph n) :=
  univ.biUnion (fun p:Vtx n×Vtx n=>
    let A:=oscNeighborhood R K p
    (A ×ˢ A).powerset)

def oscCball (K:ℕ) : ℕ := 2^((2*4^(2*K))^2)

lemma osc_space_count {n K:ℕ} {R:Graph n} (h:DegThree R) :
    (oscTraceSpace R K).card≤n*n*oscCball K := by
  classical
  have hcell (p:Vtx n×Vtx n) : let A:=oscNeighborhood R K p
      (A ×ˢ A).powerset.card≤oscCball K := by
    dsimp only
    let A:=oscNeighborhood R K p
    have hA:A.card≤2*4^(2*K) := by
      have h1:=osc_ball_card h p.1 (2*K)
      have h2:=osc_ball_card h p.2 (2*K)
      have h3:=card_union_le (oball R p.1 (2*K)) (oball R p.2 (2*K))
      change (oball R p.1 (2*K) ∪ oball R p.2 (2*K)).card≤2*4^(2*K)
      omega
    change (A ×ˢ A).powerset.card≤2^((2*4^(2*K))^2)
    rw [card_powerset,card_product,pow_two]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hA hA)
  unfold oscTraceSpace
  have hh:=card_biUnion_le_card_mul (univ : Finset (Vtx n×Vtx n))
    (fun p=>(oscNeighborhood R K p ×ˢ oscNeighborhood R K p).powerset)
    (oscCball K) (fun p _=>hcell p)
  simpa [Vtx] using hh

lemma osc_in_space {n K:ℕ} {R H:Graph n} (h:OscPrefix K H) (hs:H⊆R) :
    H∈oscTraceSpace R K := by
  obtain ⟨t,ht,hl⟩:=h
  obtain ⟨x,y,hc⟩:=hl.cover
  have h' : osupp H⊆oscNeighborhood R K (x,y) := by
    apply hc.trans
    have htk : 2*t≤2*K:=by omega
    exact union_subset_union
      ((osc_ball_graph_mono hs x _).trans (osc_ball_radius_mono R x htk))
      ((osc_ball_graph_mono hs y _).trans (osc_ball_radius_mono R y htk))
  apply mem_biUnion.mpr
  refine ⟨(x,y),mem_univ _,mem_powerset.mpr ?_⟩
  intro e he
  exact mem_product.mpr ⟨h' (osupp_fst he),h' (osupp_snd he)⟩

end SSGraphIntersections
