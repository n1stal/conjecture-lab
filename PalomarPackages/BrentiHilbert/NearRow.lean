module
public import InitialResidual

@[expose] public section
open Polynomial Finset
namespace BrentiHilbert

theorem near_row_scalar (m T W a T' W' A : ℕ)
    (hm : 6≤m) (hT : 2*T=m*(m-1)) (hW : 3*W=m*(m-1)*(m+1))
    (ha : a=T-m) (hT' : 2*T'=a*(a-1)) (hW' : 3*W'=a*(a-1)*(a+1))
    (hA : A=T'+(W-m*m)) :
    m≤T ∧ m*m≤W ∧ 60≤A ∧ m*m≤2*A ∧ (a+m)*(a+m)≤9*A ∧ m*m*m≤W' := by
  have hsub : m-1+1=m := Nat.sub_add_cancel (by omega)
  have hmT : m≤T := by
    have hh:=Nat.mul_le_mul_left m (show 2≤m-1 by omega)
    nlinarith only [hh,hT]
  have haeq : a+m=T := by omega
  have ham : 3*m≤2*a := by
    have hh:=Nat.mul_le_mul_left m (show 5≤m-1 by omega)
    nlinarith only [hh,hT,haeq]
  have ha9 : 9≤a := by omega
  have hWm : m*m+34≤W := by
    have hq : 3*m+17≤(m-1)*(m+1) := by
      have h1 : 6+(m-6)=m := by omega
      have h2:=Nat.zero_le ((m-6)*(m+3))
      nlinarith only [h1,h2,hsub]
    have hh:=Nat.mul_le_mul_left m hq
    nlinarith only [hh,hW,hm]
  have hAsum : A=T'+(W-m*m) := hA
  have hT36 : 36≤T' := by
    have h1 := Nat.mul_le_mul ha9 (show 8≤a-1 by omega)
    omega
  have h60 : 60≤A := by omega
  have hAT : a*(a-1)≤2*A := by omega
  have hn : m*m≤2*A := by
    have hh:=Nat.mul_le_mul (show m≤a by omega) (show m≤a-1 by omega)
    exact le_trans hh hAT
  have hmax : (a+m)*(a+m)≤9*A := by
    have hh : a+m≤2*a := by omega
    have h1 := Nat.mul_le_mul hh hh
    have h2 := Nat.mul_le_mul_left a (show 8*a≤9*(a-1) by omega)
    nlinarith only [h1,h2,hAT]
  have hww : m*m*m≤W' := by
    have h1 := Nat.mul_le_mul ham (show 4*m≤3*(a-1) by omega)
    have h2 := Nat.mul_le_mul h1 (show 3*m≤2*(a+1) by omega)
    nlinarith only [h2,hW']
  exact ⟨hmT,by omega,h60,hn,hmax,hww⟩

theorem one_descent_hilbert (d m : ℕ) (hm : 6≤m) :
    HilbertAt (d+2) (descentPoly (d+2) (fun _ : Fin m=>1)) := by
  let u : Fin m→ℕ := fun _=>1
  let s := initialPos m
  let t := initialNeg u
  let T := Fintype.card (Tri m)
  let W := ∑ z:Tri m,s z
  let a := T-m
  let T' := Fintype.card (Tri a)
  let W' := ∑ z:Tri a,(a-z.2.val)
  let A := T'+(W-m*m)
  have hN : Fintype.card (Σ i:Fin m,Fin (u i))=m := by
    rw [initial_card]
    simp [u]
  have htn : ∀ z,t z=m := by
    intro z
    simp [t,initialNeg]
  have hnegWeight : (∑ z:Σ i:Fin m,Fin (u i),t z)=m*m := by
    simp [htn,hN]
  obtain ⟨hmT,hmW,hA60,hN2,hmax,hW2⟩:=near_row_scalar m T W a T' W' A hm
    (tri_card m) (tri_weight m) rfl (tri_card a) (tri_weight a) rfl
  have hmass : Fintype.card (Tri m)=Fintype.card (Σ i:Fin m,Fin (u i))+a := by
    rw [hN]
    change T=m+(T-m)
    omega
  change HilbertAt (d+2) (descentPoly (d+2) u)
  apply hilbert_reduce (d+1) m
  rw [initial_residual (d+1) u (fun i=>by dsimp [u]; omega)]
  change HilbertAt (d+1) (signedPoly (d+1) s t)
  apply hilbert_reduce d a
  rw [signed_residual d a s t hmass]
  apply good_signed_hilbert d _ _ A (a+m)
  refine ⟨?_,hA60,?_,?_,?_,?_,hmax⟩
  · have hpCard : Fintype.card (Σ z:Tri m,Fin (s z))=W := by
      rw [Fintype.card_sigma]
      simp [W]
    have hnCard : Fintype.card (Σ j:(Σ i:Fin m,Fin (u i)),Fin (t j))=m*m := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      exact hnegWeight
    rw [Fintype.card_sum,hpCard,hnCard]
    change W+T'=m*m+A
    dsimp [A]
    omega
  · have hpos:=pos_sum_lower s a
    have hneg:=neg_sum_upper t a m (fun j=>by simp [htn])
    rw [hnegWeight,hN] at hneg
    have hw := Nat.mul_le_mul_left a hmW
    change a*(∑ z:Tri m,s z)+W'≤_ at hpos
    change a*(m*m)≤a*(∑ z:Tri m,s z) at hw
    omega
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [hnegWeight]
    exact hN2
  · intro z
    cases z with
    | inl z =>
      have hi:=z.2.isLt
      have hs:s z.1≤m := by simp [s,initialPos]
      simp only [positiveNext]
      omega
    | inr z =>
      simp only [positiveNext]
      omega
  · intro z
    have hi:=z.2.isLt
    have ht0 := htn z.1
    simp only [negativeNext]
    omega

#print axioms one_descent_hilbert
end BrentiHilbert
