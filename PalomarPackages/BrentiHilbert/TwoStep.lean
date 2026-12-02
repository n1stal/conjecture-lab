module
public import UniversalCount

@[expose] public section
open Finset Polynomial
namespace BrentiHilbert

theorem tri_succ_sum (M:ℕ) : Fintype.card (Tri (M+1))=∑ j∈range M,(j+1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [show (∑ i:Fin (M+1),i.val)=∑ i∈range (M+1),i from Fin.sum_univ_eq_sum_range (fun i:ℕ=>i) (M+1)]
  rw [sum_range_succ']
  simp

theorem neg_sum_upper_sharp {N : Type*} [Fintype N] (t : N→ℕ) (a M : ℕ)
    (ht : ∀ j,t j≤M) :
    (∑ z : Σ j : N,Fin (t j),negativeNext t a z)≤
      a*(∑ j : N,t j)+Fintype.card N*Fintype.card (Tri (M+1)) := by
  rw [Fintype.sum_sigma,mul_sum]
  calc
    _ = ∑ j:N,(a*t j + ∑ i∈range (t j),(i+1)) := by
      apply sum_congr rfl
      intro j _
      simp only [negativeNext,add_assoc,sum_add_distrib]
      simp [mul_comm]
      exact Fin.sum_univ_eq_sum_range (fun i:ℕ=>i) (t j)
    _ ≤ ∑ j:N,(a*t j + Fintype.card (Tri (M+1))) := by
      apply sum_le_sum
      intro j _
      apply Nat.add_le_add_left
      rw [tri_succ_sum]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (ht j)) (fun _ _ _=>Nat.zero_le _)
    _ = _ := by simp [sum_add_distrib]

theorem two_step_hilbert (d:ℕ) {m:ℕ} (u:Fin m→ℕ)
    (hu:∀i,u i≤m)
    (hN:Fintype.card (Σ i:Fin m,Fin (u i))≤Fintype.card (Tri m))
    (hS:(∑ z:Σ i:Fin m,Fin (u i),initialNeg u z)≤∑ z:Tri m,initialPos m z)
    (h60:60≤Fintype.card (Tri (Fintype.card (Tri m)-Fintype.card (Σ i:Fin m,Fin (u i))))+
      ((∑ z:Tri m,initialPos m z)-(∑ z:Σ i:Fin m,Fin (u i),initialNeg u z)))
    (hneg:(∑ z:Σ i:Fin m,Fin (u i),initialNeg u z)≤2*(Fintype.card (Tri (Fintype.card (Tri m)-Fintype.card (Σ i:Fin m,Fin (u i))))+
      ((∑ z:Tri m,initialPos m z)-(∑ z:Σ i:Fin m,Fin (u i),initialNeg u z))))
    (hmax:(Fintype.card (Tri m)-Fintype.card (Σ i:Fin m,Fin (u i))+m)^2≤
      9*(Fintype.card (Tri (Fintype.card (Tri m)-Fintype.card (Σ i:Fin m,Fin (u i))))+
      ((∑ z:Tri m,initialPos m z)-(∑ z:Σ i:Fin m,Fin (u i),initialNeg u z))))
    (hweight:Fintype.card (Σ i:Fin m,Fin (u i))*Fintype.card (Tri (m+1))≤
      ∑ z:Tri (Fintype.card (Tri m)-Fintype.card (Σ i:Fin m,Fin (u i))),
      (Fintype.card (Tri m)-Fintype.card (Σ i:Fin m,Fin (u i))-z.2.val)) :
    HilbertAt (d+2) (descentPoly (d+2) u) := by
  let s:=initialPos m
  let t:=initialNeg u
  let a:=Fintype.card (Tri m)-Fintype.card (Σ i:Fin m,Fin (u i))
  let A:=Fintype.card (Tri a)+((∑ z:Tri m,s z)-(∑ z:Σ i:Fin m,Fin (u i),t z))
  have hmass:Fintype.card (Tri m)=Fintype.card (Σ i:Fin m,Fin (u i))+a := by
    dsimp [a]
    omega
  have ht:∀z,t z≤m:=by intro z;simp [t,initialNeg]
  have hs:∀z,s z≤m:=by intro z;simp [s,initialPos]
  apply hilbert_reduce (d+1) m
  rw [initial_residual (d+1) u hu]
  change HilbertAt (d+1) (signedPoly (d+1) s t)
  apply hilbert_reduce d a
  rw [signed_residual d a s t hmass]
  apply good_signed_hilbert d _ _ A (a+m)
  refine ⟨?_,h60,?_,?_,?_,?_,?_⟩
  · have hpCard : Fintype.card ((Σ z:Tri m,Fin (s z)) ⊕ Tri a)= (∑ z:Tri m,s z)+Fintype.card (Tri a) := by
      rw [Fintype.card_sum,Fintype.card_sigma]
      simp
    have hnCard : Fintype.card (Σ z:(Σ i:Fin m,Fin (u i)),Fin (t z))=∑ z:Σ i:Fin m,Fin (u i),t z := by
      rw [Fintype.card_sigma]
      simp
    rw [hpCard,hnCard]
    have hS' : (∑ z:Σ i:Fin m,Fin (u i),t z)≤∑ z:Tri m,s z := hS
    dsimp only [A]
    omega
  · have hp:=pos_sum_lower s a
    have hq:=neg_sum_upper_sharp t a m ht
    have hS' : (∑ z:Σ i:Fin m,Fin (u i),t z)≤∑ z:Tri m,s z := hS
    have hm:=Nat.mul_le_mul_left a hS'
    have hw : Fintype.card (Σ i:Fin m,Fin (u i))*Fintype.card (Tri (m+1))≤∑ z:Tri a,(a-z.2.val) := hweight
    omega
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact hneg
  · intro z
    cases z with
    | inl z =>
      have hi:=z.2.isLt
      have hsz:=hs z.1
      simp only [positiveNext]
      omega
    | inr z =>
      simp only [positiveNext]
      omega
  · intro z
    have hi:=z.2.isLt
    have htz:=ht z.1
    simp only [negativeNext]
    omega
  · change (a+m)^2≤9*A at hmax
    rw [pow_two] at hmax
    exact hmax

#print axioms two_step_hilbert
end BrentiHilbert
