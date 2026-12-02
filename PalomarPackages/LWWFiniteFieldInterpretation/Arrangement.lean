module
public import Representation
@[expose] public section
namespace LWWField
open Set Submodule Module
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {E F W:Type*} [Fintype E] [DecidableEq E] [Field F] [Fintype F]
variable [AddCommGroup W] [Module F W] [Module.Finite F W]

abbrev ArrangementSpace (v:E→W) := Module.Dual F (Core (F:=F) v)

@[instance_reducible] def arrangementFintype (v:E→W) : Fintype (ArrangementSpace (F:=F) v) := by
  have := Module.finite_of_finite F (M:=ArrangementSpace (F:=F) v)
  exact Fintype.ofFinite _

def hyperplaneMembership (v:E→W)(e:E)(φ:ArrangementSpace (F:=F) v) : Prop :=
  φ (coreVec (F:=F) v e)=0

def representedTupleCount (v:E→W)(k:ℕ) : ℕ :=
  @tupleCount E (ArrangementSpace (F:=F) v) (arrangementFintype v) (hyperplaneMembership v) k

theorem hyperplane_intersection_rank
    (M:Matroid E)(v:E→W)(h:Represents (F:=F) M v)(S:Finset E) :
    @setCount E (ArrangementSpace (F:=F) v) (arrangementFintype v)
      (hyperplaneMembership v) S =
      (Fintype.card F)^((M.eRk univ).toNat-(M.eRk (S:Set E)).toNat) := by
  classical
  let := arrangementFintype (F:=F) v
  let U := span F (coreVec (F:=F) v '' (S:Set E))
  let T := @Finset.filter (ArrangementSpace (F:=F) v)
    (fun φ=>∀e∈S, hyperplaneMembership v e φ) (Classical.decPred _) Finset.univ
  have hmem (φ:ArrangementSpace (F:=F) v) : φ∈T ↔ φ∈U.dualAnnihilator := by
    rw [@Finset.mem_filter _ _ (Classical.decPred _) _ _,Submodule.mem_dualAnnihilator]
    simp only [Finset.mem_univ,true_and]
    constructor
    · intro hh x hx
      have hle : U≤LinearMap.ker φ := by
        apply span_le.mpr
        rintro _ ⟨e,he,rfl⟩
        exact hh e he
      exact hle hx
    · intro hh e he
      exact hh _ (subset_span ⟨e,he,rfl⟩)
  let equiv : ↑T ≃ U.dualAnnihilator := Equiv.subtypeEquivRight hmem
  have hc : T.card=Nat.card U.dualAnnihilator := by
    rw [←Nat.card_congr equiv,Nat.card_eq_fintype_card,Fintype.card_coe]
  have hdim : Module.finrank F U.dualAnnihilator =
      (M.eRk univ).toNat-(M.eRk (S:Set E)).toNat := by
    have hh := Subspace.finrank_add_finrank_dualAnnihilator_eq U
    have hU : Module.finrank F U=(M.eRk (S:Set E)).toNat := core_subset_rank M v h _
    rw [hU,core_finrank M v h] at hh
    omega
  let := Fintype.ofFinite U.dualAnnihilator
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=F),hdim] at hc
  have hT : @setCount E (ArrangementSpace (F:=F) v) (arrangementFintype v)
      (hyperplaneMembership v) S = T.card := by
    rfl
  exact hT.trans hc

def matroidChainEvaluation (M:Matroid E)(q k:ℕ) : ℤ :=
  ∑ C : NestedChain E k,(-1:ℤ)^(∑ i:Fin k,(C.val i).card) *
    ∏ i:Fin k,(q:ℤ)^((M.eRk univ).toNat-(M.eRk (C.val i:Set E)).toNat)

theorem finite_field_interpretation (M:Matroid E)(v:E→W)(h:Represents (F:=F) M v)(k:ℕ) :
    matroidChainEvaluation M (Fintype.card F) k=(representedTupleCount (F:=F) v k:ℤ) := by
  let := arrangementFintype (F:=F) v
  have he := literal_suffix_count (hyperplaneMembership (F:=F) v) k
  change @literalValue E (ArrangementSpace (F:=F) v) _ (arrangementFintype v)
    (hyperplaneMembership v) k = (representedTupleCount v k:ℤ) at he
  rw [←he]
  unfold matroidChainEvaluation literalValue
  apply Finset.sum_congr rfl
  intro C _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [hyperplane_intersection_rank M v h]
  norm_cast

#print axioms finite_field_interpretation
end
end LWWField
