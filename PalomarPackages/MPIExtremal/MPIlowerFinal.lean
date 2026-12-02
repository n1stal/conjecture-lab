module
public import MPIlowerCount
public import MPIlowerPotential
@[expose] public section
open Finset
namespace MPI

section
variable {V:Type*} [PartialOrder V] [DecidableEq V] [DecidableRel ((·≤·):V→V→Prop)]

lemma compDistinct_card (S:Finset V) (v:V) :
    (S.filter (compDistinct v)).card=(preds S v).card+(succs S v).card := by
  have he:S.filter (compDistinct v)=preds S v∪succs S v := by
    ext u
    simp only [mem_filter,compDistinct,isComp,preds,succs,mem_union]
    tauto
  rw [he,card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro u hu hw
  have h1:=mem_filter.mp hu
  have h2:=mem_filter.mp hw
  exact h1.2.2 (le_antisymm h1.2.1 h2.2.1)

theorem comp_width_total (S:Finset V) :
    totalWidths compDistinct S=S.card+2*comparableCount S := by
  unfold totalWidths width
  simp only [compDistinct_card,sum_add_distrib]
  rw [sum_succs_eq_preds]
  change comparableCount S+comparableCount S+∑ v∈S,(1:ℕ)=_
  simp
  omega

end

/-- Number of comparable pairs in the disjoint union of balanced chains. -/
def balancedChainComparable (n k:ℕ):ℕ := (balancedBudget n k-n)/2

/-- Number of linear extensions of the disjoint union of balanced chains:
interleave the chains, whose internal orders are forced. -/
def balancedChainExtensions (n k:ℕ):ℕ := n.factorial / balancedExtensions n k

lemma balancedChainComparable_iff (n k c:ℕ) (hk:0<k) :
    c≤balancedChainComparable n k ↔ n+2*c≤balancedBudget n k := by
  obtain ⟨t,ht⟩:=balancedBudget_parity n k hk
  unfold balancedChainComparable
  omega

/-- Conditional only on the separately proved exact normalization of relaxed lists. -/
theorem conjecture_13b_product_of_normalize {V:Type*} [PartialOrder V] [DecidableEq V]
    [DecidableRel ((·≤·):V→V→Prop)] (hN:NormalizeExists (V:=V)) (S:Finset V) (k:ℕ) (hk:2≤k)
    (hcomp:comparableCount S≤balancedChainComparable S.card k) :
    S.card.factorial≤extensionCount S*balancedExtensions S.card k := by
  have htotal:totalWidths compDistinct S≤balancedBudget S.card k:=by
    rw [comp_width_total]
    exact (balancedChainComparable_iff _ _ _ (by omega)).mp hcomp
  have hmod:S.card%k<k:=Nat.mod_lt _ (by omega)
  have hn:S.card=k*(S.card/k)+S.card%k:=by
    have h:=Nat.mod_add_div S.card k
    omega
  unfold balancedExtensions
  apply balanced_lower_product compDistinct extensionCount (by simp [ext_empty]) (deletion_lower hN)
    (fun v=>fun h=>h.2 rfl)
    (fun u v=>by unfold compDistinct isComp; rw [or_comm]; simp [ne_comm])
    S k (S.card/k) (S.card%k) (by omega) hn
  exact htotal

theorem conjecture_13b_of_normalize {V:Type*} [PartialOrder V] [DecidableEq V]
    [DecidableRel ((·≤·):V→V→Prop)] (hN:NormalizeExists (V:=V)) (S:Finset V) (k:ℕ) (hk:2≤k)
    (hcomp:comparableCount S≤balancedChainComparable S.card k) :
    balancedChainExtensions S.card k≤extensionCount S := by
  unfold balancedChainExtensions
  apply Nat.div_le_of_le_mul
  simpa [Nat.mul_comm] using conjecture_13b_product_of_normalize hN S k hk hcomp

end MPI
