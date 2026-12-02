module
public import GoodLift
public import PseudoforestBound
@[expose] public section
namespace JiangPolyanskii
open Finset
noncomputable section
/-- The no-radius parameter is the exact obstruction to Conjecture C; every
finite family of larger-radius forbidden finite subgraphs fails. -/
theorem disprove_from_good_lifts
    (good:∀ K:ℕ,∃ N:ℕ,0<N ∧ ∃ σ:LiftSample N,
      LocallySparse σ K ∧ ∀ b, Expands (blockGraph σ b) 200):
    ¬ConjectureC:=by
  intro h
  obtain ⟨m,sizes,H,hbig,hforall⟩:=h lambdaMinus (by have :=lambda_order.1;linarith)
  let K:=∑i:Fin m,sizes i
  obtain ⟨N,hN,σ,hSparse,hExp⟩:=good K
  have hav:∀i,¬contained (H i) (liftGraph σ):=by
    intro i hc
    obtain ⟨d,r,hr,hlt⟩:=hbig i
    let :=d
    have hW:Fintype.card (Fin (sizes i))≤K:=by
      rw [Fintype.card_fin]
      exact Finset.single_le_sum (f:=sizes) (fun _ _=>Nat.zero_le _) (mem_univ i)
    have hsmall:=small_contained_radius_le (H i) σ hSparse hW hc
    obtain ⟨j,hj⟩:=hr.1
    have hh:=hsmall j
    rw [hj] at hh
    have hlo:=lambda_order.1
    linarith
  have hsec:=lift_second σ hN hExp
  have hmult:=hforall (Vertex N) inferInstance inferInstance (liftGraph σ) inferInstance
    (lift_connected σ hN hExp) hav hsec
  rw [spectralOrder_zero,Nat.div_zero] at hmult
  exact (not_lt_of_ge hmult) (second_mult_pos (liftGraph σ) hsec)

#print axioms disprove_from_good_lifts
end
end JiangPolyanskii
