module
public import SignedInduct

@[expose] public section
open Polynomial Finset
namespace BrentiHilbert

noncomputable def descentPoly (d : ℕ) {m : ℕ} (u : Fin m→ℕ) : ℚ[X] :=
  ∑ i:Fin m,B d (-(u i:ℤ))

def initialPos (m : ℕ) (z : Tri m) : ℕ := m-z.2.val

def initialNeg {m : ℕ} (u : Fin m→ℕ) (z : Σ i:Fin m,Fin (u i)) : ℕ := m-z.2.val

theorem initial_residual (d : ℕ) {m : ℕ} (u : Fin m→ℕ) (hu : ∀ i,u i≤m) :
    shift (descentPoly (d+1) u-top (d+1) m) m =
    signedPoly d (initialPos m) (initialNeg u) := by
  classical
  unfold descentPoly top
  rw [shift_sub,shift_sum,shift_sum]
  simp only [shift_B,neg_add_eq_sub]
  have hp : ∀ (i : Fin m), B (d+1) ((m:ℤ)-u i)=
      B (d+1) m-∑ j:Fin (u i),B d ((m:ℤ)-j.val) := by
    intro i
    have h := B_diff_down d (m:ℤ) (u i)
    rw [← Fin.sum_univ_eq_sum_range] at h
    exact eq_sub_of_add_eq (by rw [add_comm]; exact (sub_eq_iff_eq_add.mp h).symm)
  have hc : ∀ i∈range m,B (d+1) ((m:ℤ)-i)=
      B (d+1) m-∑ j:Fin i,B d ((m:ℤ)-j.val) := by
    intro i hi
    have h := B_diff_down d (m:ℤ) i
    rw [← Fin.sum_univ_eq_sum_range] at h
    exact eq_sub_of_add_eq (by rw [add_comm]; exact (sub_eq_iff_eq_add.mp h).symm)
  rw [sum_congr rfl (fun i _=>hp i),sum_congr rfl hc]
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,card_range,nsmul_eq_mul]
  unfold signedPoly
  simp only [Fintype.sum_sigma,initialPos,initialNeg]
  have htri : (∑ i∈range m,∑ j:Fin i,B d ((m:ℤ)-j.val))=
      ∑ i:Fin m,∑ j:Fin i.val,B d ((m-j.val:ℕ):ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i=>∑ j:Fin i,B d ((m:ℤ)-j.val)) m]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [Int.ofNat_sub (le_trans j.isLt.le i.isLt.le)]
  have hneg : (∑ i:Fin m,∑ j:Fin (u i),B d ((m:ℤ)-j.val))=
      ∑ i:Fin m,∑ j:Fin (u i),B d ((m-j.val:ℕ):ℤ) := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [Int.ofNat_sub (le_trans j.isLt.le (hu i))]
  rw [htri,hneg]
  ring

theorem initial_card {m : ℕ} (u : Fin m→ℕ) :
    Fintype.card (Σ i:Fin m,Fin (u i))=∑ i:Fin m,u i := by
  rw [Fintype.card_sigma]
  simp

theorem initial_neg_card_bound {m D : ℕ} (u : Fin m→ℕ) (h : ∀ i,u i≤D) :
    Fintype.card (Σ i:Fin m,Fin (u i))≤m*D := by
  rw [initial_card]
  calc
    _ ≤ ∑ i:Fin m,D := sum_le_sum (fun i _=>h i)
    _ = _ := by simp

theorem initial_neg_weight_bound {m : ℕ} (u : Fin m→ℕ) :
    (∑ z:Σ i:Fin m,Fin (u i),initialNeg u z)≤
      Fintype.card (Σ i:Fin m,Fin (u i))*m := by
  calc
    _ ≤ ∑ z:Σ i:Fin m,Fin (u i),m := by
      apply sum_le_sum
      intro z hz
      simp [initialNeg]
    _ = _ := by simp

theorem initial_scalar (m D N W T : ℕ)
    (hm : 16≤m) (hD : 4*D+2≤m) (hN : N≤m*D)
    (hW : 3*W=m*(m-1)*(m+1)) (hT : 2*T=m*(m-1)) :
    let A := T-N
    N≤T ∧ 60≤A ∧ N≤2*A ∧ m*m≤9*A ∧ N*m≤W := by
  dsimp
  have h1 : 1≤m := by omega
  have hsub : m-1+1=m := Nat.sub_add_cancel h1
  have h4 : 4*N≤m*(m-2) := by
    have hh:=Nat.mul_le_mul_left m (show 4*D≤m-2 by omega)
    nlinarith only [hN,hh]
  have hNt : N≤T := by
    have h2:=Nat.mul_le_mul_left m (show m-2≤m-1 by omega)
    nlinarith only [h4,hT,h2]
  have hAeq : T-N+N=T := Nat.sub_add_cancel hNt
  have hm2 : m-2+2=m := Nat.sub_add_cancel (by omega)
  have hA : m*m≤4*(T-N) := by
    have hmul:=congrArg (fun x:ℕ=>m*x) hm2
    have hmul':=congrArg (fun x:ℕ=>m*x) hsub
    nlinarith only [h4,hT,hAeq,hmul,hmul']
  have h60 : 60≤T-N := by
    have hsq:=Nat.mul_le_mul hm hm
    nlinarith only [hA,hsq]
  have hn : N≤2*(T-N) := by
    have hmul:=congrArg (fun x:ℕ=>m*x) hm2
    nlinarith only [h4,hA,hmul]
  have hmax : m*m≤9*(T-N) := by omega
  have hw : N*m≤W := by
    have h3 : 3*D≤m-1 := by omega
    have hh:=Nat.mul_le_mul h3 (show m≤m+1 by omega)
    have hh' := Nat.mul_le_mul_left m hh
    have hNm:=Nat.mul_le_mul_right m hN
    nlinarith only [hh',hNm,hW]
  exact ⟨hNt,h60,hn,hmax,hw⟩

theorem initial_good {m D : ℕ} (u : Fin m→ℕ)
    (hm : 16≤m) (hD : 4*D+2≤m) (hu : ∀ i,u i≤D) :
    GoodMass (initialPos m) (initialNeg u)
      (Fintype.card (Tri m)-Fintype.card (Σ i:Fin m,Fin (u i))) m := by
  let N := Fintype.card (Σ i:Fin m,Fin (u i))
  let T := Fintype.card (Tri m)
  let W := ∑ z:Tri m,(m-z.2.val)
  obtain ⟨hNt,ha,hn,hmax,hw⟩ := initial_scalar m D N W T hm hD
    (initial_neg_card_bound u hu) (tri_weight m) (tri_card m)
  change GoodMass _ _ (T-N) m
  refine ⟨?_,ha,?_,hn,?_,?_,hmax⟩
  · change T=N+(T-N)
    omega
  · exact le_trans (initial_neg_weight_bound u) hw
  · intro z
    simp [initialPos]
  · intro z
    simp [initialNeg]

theorem large_descent_hilbert (d : ℕ) {m D : ℕ} (u : Fin m→ℕ)
    (hm : 16≤m) (hD : 4*D+2≤m) (hu : ∀ i,u i≤D) :
    HilbertAt d (descentPoly d u) := by
  cases d with
  | zero =>
    refine ⟨m,?_⟩
    simp [descentPoly]
  | succ d =>
    apply hilbert_reduce d m
    rw [initial_residual d u (fun i=>le_trans (hu i) (by omega))]
    exact good_signed_hilbert d _ _ _ _ (initial_good u hm hD hu)

#print axioms large_descent_hilbert
end BrentiHilbert
