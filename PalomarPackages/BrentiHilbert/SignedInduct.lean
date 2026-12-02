module
public import SignedCriterion

@[expose] public section
open Polynomial Finset
namespace BrentiHilbert

theorem scalar_update (a M A n n' W : ℕ)
    (ha : 60≤a) (hM : M*M≤9*a) (hA : a*(a-1)≤2*A)
    (hn : n≤2*a) (hn' : n'≤n*M) (hW : 3*W=a*(a-1)*(a+1)) :
    60≤A ∧ n'≤2*A ∧ (a+M)*(a+M)≤9*A ∧ n*M*M≤W := by
  have ha1 : 1≤a := by omega
  have hsub : a-1+1=a := Nat.sub_add_cancel ha1
  have h2M : 2*M<a := by
    by_contra! h
    have hs := Nat.mul_le_mul h h
    have hbig := Nat.mul_lt_mul_of_pos_right (show 36<a by omega) (show 0<a by omega)
    nlinarith only [hs,hM,hbig]
  have hsmall : 2*M≤a-1 := by omega
  have h60 : 60≤A := by
    have hh := Nat.mul_le_mul_left a (show 2≤a-1 by omega)
    nlinarith only [hh,hA,ha]
  have hN : n'≤2*A := by
    have h1 := Nat.mul_le_mul_right M hn
    have h2 := Nat.mul_le_mul_left a hsmall
    nlinarith only [hn',h1,h2,hA]
  have hmax : (a+M)*(a+M)≤9*A := by
    have hh : a+M≤2*a := by omega
    have h1 := Nat.mul_le_mul hh hh
    have h2 := Nat.mul_le_mul_left a (show 8*a≤9*(a-1) by omega)
    nlinarith only [h1,h2,hA]
  have hweight : n*M*M≤W := by
    have h1 := Nat.mul_le_mul hn hM
    have h2 := Nat.mul_le_mul (show 54≤a-1 by omega) (show a≤a+1 by omega)
    have h3 := Nat.mul_le_mul_left a h2
    nlinarith only [h1,h3,hW]
  exact ⟨h60,hN,hmax,hweight⟩

theorem pos_sum_lower {P : Type*} [Fintype P] (s : P→ℕ) (a : ℕ) :
    a*(∑ i : P,s i)+(∑ z : Tri a,(a-z.2.val))≤
      ∑ z : (Σ i : P,Fin (s i)) ⊕ Tri a,positiveNext s a z := by
  simp only [Fintype.sum_sum_type,Fintype.sum_sigma,positiveNext]
  apply Nat.add_le_add_right
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  calc
    a*s i = ∑ j:Fin (s i),a := by simp [mul_comm]
    _ ≤ ∑ j:Fin (s i),(a+j.val+1) := by
      apply sum_le_sum
      intro j hj
      omega

theorem neg_sum_upper {N : Type*} [Fintype N] (t : N→ℕ) (a M : ℕ)
    (ht : ∀ j,t j≤M) :
    (∑ z : Σ j : N,Fin (t j),negativeNext t a z)≤
      a*(∑ j : N,t j)+Fintype.card N*M*M := by
  rw [Fintype.sum_sigma]
  have hb : (∑ j:N, t j)≤Fintype.card N*M := by
    calc
      (∑ j:N,t j)≤∑ j:N,M := sum_le_sum (fun j _=>ht j)
      _ = Fintype.card N*M := by simp
  calc
    _ ≤ ∑ j:N,(t j*(a+M)) := by
      apply sum_le_sum
      intro j hj
      calc
        _ ≤ ∑ i:Fin (t j),(a+M) := by
          apply sum_le_sum
          intro i hi
          have := i.isLt
          have hti := ht j
          simp only [negativeNext]
          omega
        _ = _ := by simp
    _ = (∑ j:N,t j)*(a+M) := by rw [sum_mul]
    _ = a*(∑ j:N,t j)+(∑ j:N,t j)*M := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right M hb) _

theorem good_next {P N : Type*} [Fintype P] [Fintype N]
    {s : P→ℕ} {t : N→ℕ} {a M : ℕ} (h : GoodMass s t a M) :
    let A := Fintype.card (Tri a)+((∑ i:P,s i)-(∑ j:N,t j))
    GoodMass (positiveNext s a) (negativeNext t a) A (a+M) := by
  dsimp only
  let A := Fintype.card (Tri a)+((∑ i:P,s i)-(∑ j:N,t j))
  let W := ∑ z:Tri a,(a-z.2.val)
  have hposCard : Fintype.card ((Σ i:P,Fin (s i)) ⊕ Tri a)=
      (∑ i:P,s i)+Fintype.card (Tri a) := by
    rw [Fintype.card_sum,Fintype.card_sigma]
    simp
  have hnegCard : Fintype.card (Σ j:N,Fin (t j))=∑ j:N,t j := by
    rw [Fintype.card_sigma]
    simp
  have hnegBound : Fintype.card (Σ j:N,Fin (t j))≤Fintype.card N*M := by
    rw [hnegCard]
    calc
      (∑ j:N,t j)≤∑ j:N,M := sum_le_sum (fun j _=>h.tpos j)
      _ = _ := by simp
  have hA : a*(a-1)≤2*A := by
    have ht := tri_card a
    dsimp [A]
    omega
  obtain ⟨hA60,hn,hmax,hw⟩:=scalar_update a M A (Fintype.card N)
    (Fintype.card (Σ j:N,Fin (t j))) W h.high h.maxsq hA h.negative hnegBound (tri_weight a)
  change GoodMass (positiveNext s a) (negativeNext t a) A (a+M)
  refine ⟨?_,hA60,?_,hn,?_,?_,hmax⟩
  · rw [hposCard,hnegCard]
    dsimp [A]
    have := h.weight
    omega
  · have hp := pos_sum_lower s a
    have hq := neg_sum_upper t a M h.tpos
    have hm := Nat.mul_le_mul_left a h.weight
    dsimp [W] at hw
    omega
  · intro z
    cases z with
    | inl z =>
      have hi:=z.2.isLt
      have hs:=h.spos z.1
      simp only [positiveNext]
      omega
    | inr z =>
      simp only [positiveNext]
      omega
  · intro z
    have hi:=z.2.isLt
    have ht:=h.tpos z.1
    simp only [negativeNext]
    omega

theorem good_signed_hilbert (d : ℕ) {P N : Type} [Fintype P] [Fintype N]
    (s : P→ℕ) (t : N→ℕ) (a M : ℕ) (h : GoodMass s t a M) :
    HilbertAt d (signedPoly d s t) := by
  induction d generalizing P N a M with
  | zero =>
    refine ⟨a,?_⟩
    simp only [signedPoly,B_zero,sum_const,card_univ,nsmul_eq_mul,mul_one,h.mass,Nat.cast_add]
    simp
  | succ d ih =>
    apply hilbert_reduce d a
    rw [signed_residual d a s t h.mass]
    exact ih _ _ _ _ (good_next h)

#print axioms good_signed_hilbert

end BrentiHilbert
