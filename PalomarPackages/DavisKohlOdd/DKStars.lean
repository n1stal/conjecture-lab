module
public import DKMatching
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.NatCard
public import Mathlib.SetTheory.Cardinal.Finite
@[expose] public section
namespace DK
open Finset BigOperators
def Budget (n t k:ℕ) := {s:Fin n→ℕ // k+(∑ i,s i)≤t}
instance budgetFinite (n t k:ℕ) : Finite (Budget n t k) := by
  apply Finite.of_injective (f:=fun s:Budget n t k=>(fun i:Fin n=>(⟨s.1 i,by
    have h:s.1 i≤∑ j,s.1 j:=single_le_sum (fun j _=>Nat.zero_le _) (mem_univ i)
    have hh:=s.2
    omega⟩:Fin (t+1))))
  intro s u h
  apply Subtype.ext
  funext i
  exact congrArg Fin.val (congrFun h i)
noncomputable def budgetToSum (n t k:ℕ) (hk:k≤t) :
    Budget n t k ≃ {s:Fin (n+1)→ℕ // (∑ i,s i)=t-k} where
  toFun s:=⟨Fin.cons (t-k-∑ i,s.1 i) s.1,by
    rw [Fin.sum_univ_succ,Fin.cons_zero]
    simp only [Fin.cons_succ]
    have hh:=s.2
    omega⟩
  invFun s:=⟨fun i=>s.1 i.succ,by
    have h:=s.2
    rw [Fin.sum_univ_succ] at h
    change k+(∑ i:Fin n,s.1 i.succ)≤t
    omega⟩
  left_inv s:=by
    apply Subtype.ext
    change (fun i:Fin n=>(@Fin.cons n (fun _=>ℕ) (t-k-(∑ j,s.1 j)) s.1) i.succ)=s.1
    funext i
    simp
  right_inv s:=by
    apply Subtype.ext
    change @Fin.cons n (fun _=>ℕ) (t-k-(∑ i:Fin n,s.1 i.succ)) (fun i:Fin n=>s.1 i.succ)=s.1
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp only [Fin.cons_zero]
      have h:=s.2
      rw [Fin.sum_univ_succ] at h
      omega
    · simp
theorem card_budget (n t k:ℕ) (hn:0<n) :
    Nat.card (Budget n t k) = (t+n-k).choose n := by
  by_cases hk:k≤t
  · calc
      Nat.card (Budget n t k) = Nat.card {s:Fin (n+1)→ℕ // (∑ i,s i)=t-k} :=
        Nat.card_congr (budgetToSum n t k hk)
      _ = Nat.card (Sym (Fin (n+1)) (t-k)) :=
        Nat.card_congr (Sym.equivNatSumOfFintype _ _).symm
      _ = (t+n-k).choose n := by
        rw [Sym.natCard_sym_eq_choose,Nat.card_fin]
        have h:n+1+(t-k)-1=t+n-k:=by omega
        rw [h,Nat.choose_symm_of_eq_add (show t+n-k=n+(t-k) by omega)]
  · have hempty:IsEmpty (Budget n t k):=⟨fun s=>by have hh:=s.2;omega⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hempty)]
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm
#print axioms card_budget
end DK
