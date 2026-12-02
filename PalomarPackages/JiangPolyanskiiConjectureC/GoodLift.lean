module
public import ConjectureModel
public import LiftEigen
public import LiftConnected
public import LocalSparsity
@[expose] public section
namespace JiangPolyanskii
open Finset
noncomputable section

/-- Combining the two independently counted bad-event probabilities yields one
actual finite lift with both internal expansion and all small sets sparse. -/
theorem exists_good_lift
    (expansionBound:∀ N:ℕ,0<N→
      uniformProb (LiftSample N) (fun σ=>∃b:Bool,¬Expands (blockGraph σ b) 200)≤1/2)
    (K:ℕ) : ∃ N:ℕ,0<N ∧ ∃ σ:LiftSample N,
      LocallySparse σ K ∧ ∀ b,Expands (blockGraph σ b) 200:=by
  obtain ⟨M,hM⟩:=exists_nat_gt (4*localConstant K)
  let N:=M+2*(K+1)
  have hN:0<N:=by dsimp [N];omega
  have hNlarge:2*(K+1)≤N:=by dsimp [N];omega
  have hNR:(4*localConstant K:ℝ)<N:=by
    have hMN:(M:ℝ)≤N:=by exact_mod_cast Nat.le_add_right M (2*(K+1))
    linarith
  have hsp:=local_sparsity_prob N K hNlarge
  have hsmall:localConstant K/(N:ℝ)<1/4:=by
    apply (div_lt_iff₀ (show 0<(N:ℝ) by exact_mod_cast hN)).2
    linarith
  have hex:=expansionBound N hN
  let P:LiftSample N→Prop:=fun σ=>¬LocallySparse σ K
  let Q:LiftSample N→Prop:=fun σ=>∃b:Bool,¬Expands (blockGraph σ b) 200
  have hbad:=uniformProb_union_two P Q
  change uniformProb (LiftSample N) P≤_ at hsp
  change uniformProb (LiftSample N) Q≤_ at hex
  have hprob:uniformProb (LiftSample N) (fun σ=>P σ∨Q σ)<1:=by linarith
  obtain ⟨σ,hσ⟩:=uniformProb_lt_one_exists_not _ hprob
  refine ⟨N,hN,σ,?_,?_⟩
  · by_contra h; exact hσ (Or.inl h)
  · intro b;by_contra h;exact hσ (Or.inr ⟨b,h⟩)


#print axioms exists_good_lift
end
end JiangPolyanskii
