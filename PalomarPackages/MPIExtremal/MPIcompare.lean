module
public import MPIposet
@[expose] public section
open Finset
namespace MPI
universe u
section
variable {V:Type u} [hP : PartialOrder V] [hE : DecidableEq V] [hL : DecidableRel (fun a b : V => a ≤ b)]

def succs (S:Finset V) (v:V):Finset V:=S.filter (fun u=>v≤u ∧ u≠v)

/-- Each unordered pair of distinct comparable elements is counted once, by its larger endpoint. -/
def comparableCount (S:Finset V):ℕ := ∑ v∈S,(preds S v).card

lemma local_pair_partition (S:Finset V) {v:V} (hv:v∈S) :
    width incomp S v+(preds S v).card+(succs S v).card=S.card := by
  have hf : S.filter (fun u=>u=v)={v} := by
    ext u
    simp only [mem_filter,mem_singleton]
    constructor
    · exact fun h=>h.2
    · intro h
      exact ⟨h ▸ hv,h⟩
  unfold width preds succs
  calc
    _ = (S.filter (incomp v)).card+(S.filter (fun u=>u=v)).card+
          (S.filter (fun u=>u≤v ∧ u≠v)).card+
          (S.filter (fun u=>v≤u ∧ u≠v)).card := by rw [hf,card_singleton]
    _ = ∑ u∈S, ((if incomp v u then 1 else 0)+(if u=v then 1 else 0)+
          (if u≤v ∧ u≠v then 1 else 0)+(if v≤u ∧ u≠v then 1 else 0):ℕ) := by
      simp only [card_filter,←sum_add_distrib]
    _ = ∑ u∈S,(1:ℕ) := by
      apply sum_congr rfl
      intro u hu
      by_cases he:u=v
      · subst u
        simp [incomp]
      · by_cases h:u≤v
        · have hn:¬v≤u:=fun h'=>he (le_antisymm h h')
          simp [incomp,h,hn,he]
        · by_cases hn:v≤u
          · simp [incomp,h,hn,he]
          · simp [incomp,h,hn,he]
    _ = S.card := by simp

lemma sum_succs_eq_preds (S:Finset V) :
    ∑ v∈S,(succs S v).card = comparableCount S := by
  unfold succs comparableCount preds
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  by_cases h:u=v
  · subst u; simp
  · simp [h,Ne.symm h]

theorem width_comparable (S:Finset V) :
    totalWidths incomp S+2*comparableCount S = S.card^2 := by
  have h : (∑ v∈S, (width incomp S v+(preds S v).card+(succs S v).card)) =
      ∑ v∈S,S.card := sum_congr rfl (fun v hv=>local_pair_partition S hv)
  rw [sum_add_distrib,sum_add_distrib,sum_succs_eq_preds] at h
  change totalWidths incomp S+comparableCount S+comparableCount S =
    ∑ v∈S,S.card at h
  simp [pow_two] at h ⊢
  omega

end

/-- Number of ordered pairs of members (including equal pairs) lying within
one block of the balanced k-block ordinal sum of n elements. -/
def balancedBudget (n k:ℕ):ℕ :=
  (k-n%k)*(n/k)^2+(n%k)*(n/k+1)^2

/-- Number of linear extensions of the balanced ordinal sum of k antichains
of an n-element ground set. -/
def balancedExtensions (n k:ℕ):ℕ :=
  (n/k).factorial^(k-n%k)*(n/k+1).factorial^(n%k)

/-- McDiarmid--Penman--Iliopoulos Conjecture 12(b).
The hypothesis uses the equivalent doubled-comparability form: if B is the
balanced ordinal sum, its comparable count is (n²-balancedBudget n k)/2.
The statement is the full finite extremal upper bound, for arbitrary k≥2. -/
theorem conjecture_12b {V:Type u} [hP : PartialOrder V] [hE : DecidableEq V]
    [hL : DecidableRel (fun a b : V => a ≤ b)] (S:Finset V) (k:ℕ) (hk:2≤k)
    (hcomp:S.card^2 ≤ balancedBudget S.card k+2*comparableCount S) :
    extensionCount S≤balancedExtensions S.card k := by
  have hc:totalWidths incomp S ≤ balancedBudget S.card k:=by
    have h:=width_comparable S
    omega
  have hmod:S.card%k<k:=Nat.mod_lt _ (by omega)
  have hn:S.card=k*(S.card/k)+S.card%k:=by
    have h:=Nat.mod_add_div S.card k
    omega
  unfold balancedExtensions
  apply balanced_upper incomp extensionCount (by simp [ext_empty]) deletion_bound
    (fun v=>fun h=>h.1 le_rfl)
    (fun u v=>and_comm) S k (S.card/k) (S.card%k) (by omega) hn
  exact hc

#print axioms conjecture_12b
end MPI
