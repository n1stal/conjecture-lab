module
public import CutCounting
@[expose] public section
namespace JiangPolyanskii
open Finset
open scoped BigOperators
noncomputable section
variable {V:Type*} [Fintype V] [DecidableEq V]
variable (G:SimpleGraph V) [DecidableRel G.Adj]

def cutIn (S:Finset V) : ℝ := ∑ u:V,∑ v:V,if G.Adj u v ∧ u∈S ∧ v∈S then 1 else 0
def cutOut (S:Finset V) : ℝ := ∑ u:V,∑ v:V,if G.Adj u v ∧ u∈S ∧ v∉S then 1 else 0

lemma boundary_twice (S:Finset V) : directedBoundary G S=2*cutOut G S := by
  classical
  have hs : (∑u:V,∑ v:V,if G.Adj u v ∧ u∉S ∧ v∈S then (1:ℝ) else 0)=cutOut G S := by
    rw [Finset.sum_comm]
    unfold cutOut
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    have h : (G.Adj v u ∧ v∉S ∧ u∈S) ↔ (G.Adj u v ∧ u∈S ∧ v∉S) := by
      rw [G.adj_comm]
      tauto
    exact if_congr h rfl rfl
  -- rewrite only the second copy of cutOut below by a symmetric sum
  rw [two_mul]
  calc
    _ = cutOut G S + (∑u:V,∑ v:V,if G.Adj u v ∧ u∉S ∧ v∈S then (1:ℝ) else 0) := by
      unfold directedBoundary cutOut
      simp only [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      by_cases ha:G.Adj u v <;> by_cases hu:u∈S <;> by_cases hv:v∈S <;> simp [ha,hu,hv]
    _ = _ := by rw [hs]

lemma cut_in_out (S:Finset V) (d:ℕ) (hd:∀u,G.degree u=d) :
    cutIn G S+cutOut G S=(d:ℝ)*S.card := by
  classical
  unfold cutIn cutOut
  rw [←Finset.sum_add_distrib]
  calc
    _ = ∑u:V,if u∈S then (d:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      rw [←Finset.sum_add_distrib]
      by_cases hu:u∈S
      · simp only [hu,true_and,ite_eq_left]
        calc
          _ = ∑v:V,if G.Adj u v then (1:ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro v _
            by_cases ha:G.Adj u v <;> by_cases hv:v∈S <;> simp [ha,hv]
          _ = (d:ℝ) := by
            rw [←Finset.sum_filter]
            have he:(univ.filter (G.Adj u))=G.neighborFinset u := by
              ext v; simp
            rw [he]
            simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
            exact_mod_cast hd u
      · simp [hu]
    _ = _ := by rw [←Finset.sum_filter]; simp [mul_comm]

lemma cutIn_card (S:Finset V) :
    cutIn G S=(((S×ˢS).filter fun p=>G.Adj p.1 p.2).card:ℝ) := by
  classical
  have he : (univ:Finset (V×V)).filter (fun p=>G.Adj p.1 p.2 ∧ p.1∈S ∧ p.2∈S) =
      (S×ˢS).filter (fun p=>G.Adj p.1 p.2) := by
    ext p; simp only [mem_filter,mem_univ,true_and,mem_product]; tauto
  unfold cutIn
  -- convert rectangular sum to the product finset
  calc
    _ = ∑p:V×V,if G.Adj p.1 p.2 ∧ p.1∈S ∧ p.2∈S then (1:ℝ) else 0 := by
      rw [←Finset.univ_product_univ,Finset.sum_product]
    _ = _ := by rw [←Finset.sum_filter,he]; simp

theorem cut_boundary_fail {N:ℕ} (b:Bool) (S:Finset (BlockV N)) (σ:LiftSample N)
    (h:directedBoundary (blockGraph σ b) S<2*200*(S.card:ℝ)) :
    900*S.card≤(cutSuccess b S σ).card := by
  have h1:=boundary_twice (blockGraph σ b) S
  have h2:=cut_in_out (blockGraph σ b) S (if b then 2000 else 2001) (block_degree σ b)
  have h3:=cutIn_card (blockGraph σ b) S
  change cutIn (blockGraph σ b) S=((directedInternal b S σ).card:ℝ) at h3
  rw [directedInternal_card_double,←cutSuccess_card_internal,Nat.cast_mul,Nat.cast_ofNat] at h3
  have hs:(0:ℝ)≤S.card:=by positivity
  have hh:(900*S.card:ℝ)≤(cutSuccess b S σ).card := by
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Nat.cast_ofNat] at h2 <;> linarith
  exact_mod_cast hh

#print axioms cut_boundary_fail
end
end JiangPolyanskii
