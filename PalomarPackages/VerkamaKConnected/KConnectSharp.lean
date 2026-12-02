module

public import KConnectPathDegree
public import KConnectCount

@[expose] public section

set_option autoImplicit false
namespace VerkamaOptimal
open SimpleGraph
open scoped BigOperators
noncomputable section

def halfSwap (k : ℕ) (i : Fin (2*k)) : Fin (2*k) :=
  ⟨if i.val < k then i.val+k else i.val-k,by
    have := i.isLt
    split <;> omega⟩

theorem halfSwap_involutive (k : ℕ) : Function.Involutive (halfSwap k) := by
  intro i
  apply Fin.ext
  change (if (halfSwap k i).val < k then (halfSwap k i).val+k else (halfSwap k i).val-k)=i.val
  unfold halfSwap
  simp only
  have := i.isLt
  split <;> split <;> omega

def halfPerm (k : ℕ) : Equiv.Perm (Fin (2*k)) := (halfSwap_involutive k).toPerm _

theorem half_adj (k : ℕ) (a b : Fin (2*k)) :
    (valueGraph (halfPerm k)).Adj a b ↔ (a.val < k ∧ k ≤ b.val) ∨ (b.val < k ∧ k ≤ a.val) := by
  change (a < b ∧ halfSwap k b < halfSwap k a) ∨ (b < a ∧ halfSwap k a < halfSwap k b) ↔ _
  change (a.val < b.val ∧ (halfSwap k b).val<(halfSwap k a).val) ∨
    (b.val < a.val ∧ (halfSwap k a).val<(halfSwap k b).val) ↔ _
  unfold halfSwap
  simp only
  have := a.isLt
  have := b.isLt
  by_cases ha : a.val < k <;> by_cases hb : b.val < k <;> simp [ha,hb] <;> omega

theorem half_connected (k : ℕ) (hk : 1 ≤ k) :
    KConnected (valueGraph (halfPerm k)) k := by
  refine ⟨by omega,?_⟩
  intro S hS
  let A := (low k : Finset (Fin (2*k)))
  let B := (high k : Finset (Fin (2*k)))
  have hA : A.card=k := low_card (by omega)
  have hB : B.card=k := high_card (by omega)
  obtain ⟨a,ha,haS⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : S.card < A.card)
  obtain ⟨b,hb,hbS⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : S.card < B.card)
  let a' : {v : Fin (2*k) // v ∈ ((S : Set (Fin (2*k)))ᶜ)} := ⟨a,by simpa using haS⟩
  let b' : {v : Fin (2*k) // v ∈ ((S : Set (Fin (2*k)))ᶜ)} := ⟨b,by simpa using hbS⟩
  let G := (valueGraph (halfPerm k)).induce ((S : Set (Fin (2*k)))ᶜ)
  have hal := (mem_low _).mp ha
  have hbh0 := (mem_high _).mp hb
  have hbh : k ≤ b.val := by omega
  letI : Nonempty {v : Fin (2*k) // v ∈ ((S : Set (Fin (2*k)))ᶜ)} := ⟨a'⟩
  apply SimpleGraph.Connected.mk
  intro u v
  have he (u v : {x : Fin (2*k) // x ∈ ((S : Set (Fin (2*k)))ᶜ)}) :
      G.Adj u v ↔ (u.val.val < k ∧ k ≤ v.val.val) ∨ (v.val.val < k ∧ k ≤ u.val.val) :=
    half_adj k u.val v.val
  by_cases hu : u.val.val < k <;> by_cases hv : v.val.val < k
  · have h1 : G.Adj u b' := (he _ _).mpr (Or.inl ⟨hu,hbh⟩)
    have h2 : G.Adj b' v := (he _ _).mpr (Or.inr ⟨hv,hbh⟩)
    exact h1.reachable.trans h2.reachable
  · exact ((he _ _).mpr (Or.inl ⟨hu,by omega⟩)).reachable
  · exact ((he _ _).mpr (Or.inr ⟨hv,by omega⟩)).reachable
  · have h1 : G.Adj u a' := (he _ _).mpr (Or.inr ⟨hal,by omega⟩)
    have h2 : G.Adj a' v := (he _ _).mpr (Or.inl ⟨hal,by omega⟩)
    exact h1.reachable.trans h2.reachable

theorem half_degree (k : ℕ) (v : Fin (2*k)) :
    (nbr (valueGraph (halfPerm k)) Finset.univ v).card = k := by
  by_cases hv : v.val < k
  · have he : nbr (valueGraph (halfPerm k)) Finset.univ v = high k := by
      ext w
      rw [mem_nbr,mem_high,half_adj]
      simp only [Finset.mem_univ,true_and]
      omega
    rw [he,high_card (by omega)]
  · have he : nbr (valueGraph (halfPerm k)) Finset.univ v = low k := by
      ext w
      rw [mem_nbr,mem_low,half_adj]
      simp only [Finset.mem_univ,true_and]
      omega
    rw [he,low_card (by omega)]

theorem sharpness (k : ℕ) (hk : 1 ≤ k) :
    ∃ π : Equiv.Perm (Fin (2*k)), KConnected (valueGraph π) k ∧ invCount π=k*k := by
  refine ⟨halfPerm k,half_connected k hk,?_⟩
  have h := degree_sum_inv (halfPerm k)
  simp only [half_degree,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  change (2*k)*k=2*invCount (halfPerm k) at h
  have hm : (2*k)*k=2*(k*k) := by ring
  omega

#print axioms sharpness
end
end VerkamaOptimal
