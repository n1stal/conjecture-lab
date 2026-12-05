module
public import SSOscGlobal
public import SSOscTraces
@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

/-- The exact maximum over all labelled graph families in the complete graph. -/
noncomputable def oscMax (L : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((univ : Finset (Graph n)).powerset.filter (FamilyOK (OscTarget L))).sup Finset.card

lemma le_oscMax {n : ℕ} {L : Set ℕ} {F : Finset (Graph n)}
    (h:FamilyOK (OscTarget L) F) : F.card ≤ oscMax L n := by
  classical
  apply Finset.le_sup (f:=Finset.card)
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ F),h⟩

lemma oscMax_le {n B : ℕ} {L : Set ℕ}
    (h:∀ F : Finset (Graph n), FamilyOK (OscTarget L) F → F.card ≤ B) :
    oscMax L n ≤ B := by
  classical
  apply Finset.sup_le
  exact fun F hF=>h F (Finset.mem_filter.mp hF).2

noncomputable def oscPrefixC (K:ℕ) : ℕ := (osc_prefix_bound K).choose

noncomputable def oscSeq : ℕ → ℕ
  | 0 => 3
  | i+1 => 64*(i+2)*(oscPrefixC (12*oscSeq i)+1) + 48*oscSeq i + 3

lemma oscSeq_lt_succ (i:ℕ) : oscSeq i < oscSeq (i+1) := by
  rw [oscSeq]; omega

lemma oscSeq_mono : StrictMono oscSeq := strictMono_nat_of_lt_succ oscSeq_lt_succ

lemma oscSeq_large (i:ℕ) : i+3≤oscSeq i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => have := oscSeq_lt_succ i;omega

noncomputable def oscLevels : Set ℕ := Set.range fun i=>12*oscSeq i

lemma osc_valley (i:ℕ) : (i+1)*oscMax oscLevels (oscSeq (i+1)) ≤ (oscSeq (i+1))^6 := by
  classical
  let v:=oscSeq (i+1)
  let K:=12*oscSeq i
  let C:=oscPrefixC K
  have vp:1≤v:=by have:=oscSeq_large (i+1);change 1≤oscSeq (i+1);omega
  have coef : (i+1)*(32*C)≤v := by
    dsimp only [v];rw [oscSeq];change _ ≤64*(i+2)*(C+1)+48*oscSeq i+3
    nlinarith only [Nat.zero_le C,Nat.zero_le i,Nat.zero_le (i*C),Nat.zero_le (oscSeq i)]
  have hv : oscMax oscLevels v ≤ C*(v+1)^5 := by
    apply oscMax_le
    intro F hF
    apply (osc_prefix_bound K).choose_spec v F
    refine ⟨hF.1,?_⟩
    intro G hg H hh he
    obtain ⟨t,ht,hlev⟩:=hF.2 G hg H hh he
    obtain ⟨j,rfl⟩:=ht
    have hs : (osupp (G∩H)).card≤v :=by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (osupp (G∩H))
    have hj : j≤ i :=by
      by_contra! hn
      have hh' : v≤oscSeq j :=oscSeq_mono.monotone (by omega)
      rw [hlev.vertices] at hs
      change 2*(12*oscSeq j) ≤ v at hs
      omega
    exact ⟨_,Nat.mul_le_mul_left 12 (oscSeq_mono.monotone hj),hlev⟩
  have hp : (v+1)^5≤32*v^5:=by
    calc (v+1)^5≤(2*v)^5:=Nat.pow_le_pow_left (by omega) 5
         _ = _ :=by ring
  calc (i+1)*oscMax oscLevels v ≤ (i+1)*(C*(32*v^5)) :=
         Nat.mul_le_mul_left _ (hv.trans (Nat.mul_le_mul_left _ hp))
       _ = ((i+1)*(32*C))*v^5 := by ring
       _ ≤ v*v^5 :=Nat.mul_le_mul_right _ coef
       _ = v^6 :=by ring

/-- At arbitrary late ground sizes the normalized extremal number is
arbitrarily small, even though the same fixed level set admits positive peaks. -/
theorem osc_arbitrarily_small (Q N:ℕ) : ∃ n≥N,0<n ∧ Q*oscMax oscLevels n≤n^6 :=by
  let i:=max Q N
  have hN : N≤ i:=le_max_right _ _
  have hQ : Q≤ i:=le_max_left _ _
  have h:=oscSeq_large (i+1)
  exact ⟨_,by omega,by omega,(Nat.mul_le_mul_right _ (show Q≤ i+1 by omega)).trans (osc_valley i)⟩

end SSGraphIntersections
#print axioms SSGraphIntersections.osc_arbitrarily_small


