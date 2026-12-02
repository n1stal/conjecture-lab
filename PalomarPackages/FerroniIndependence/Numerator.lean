module
public import CoeffIdentity
public import ActualCount
public import Parity
@[expose] public section
open Finset Polynomial
namespace FerroniIndependence

theorem sum_range_eq_of_zeros {R : Type*} [AddCommMonoid R] (u v : ℕ) (f : ℕ→R)
    (h : ∀ j, u≤j ∨ v≤j → f j = 0) :
    (∑ j ∈ range u,f j) = ∑ j ∈ range v,f j := by
  rcases le_total u v with huv|hvu
  · apply sum_subset (range_mono huv)
    intro j hj hjn
    exact h j (Or.inl (by grind))
  · symm
    apply sum_subset (range_mono hvu)
    intro j hj hjn
    exact h j (Or.inr (by grind))

theorem shifted_fixed_range (k m q : ℕ) (hk : k+1<m) :
    (q+k).choose k * (q+(m-k-1)-1).choose (m-k-1) =
    ∑ j ∈ range (m/2), (k+1).choose (j+1) * (m-k-2).choose j * K (m-1) q (j+1) := by
  rw [shifted_binomial k (m-k-1) q (by omega)]
  simp only [fc,show m-k-1-1=m-k-2 by omega,show k+(m-k-1)=m-1 by omega]
  apply sum_range_eq_of_zeros
  intro j hj
  rcases hj with hj|hj
  · rw [Nat.choose_eq_zero_of_lt (by omega : m-k-2<j)]
    simp
  · by_cases hkj : k+1<j+1
    · rw [Nat.choose_eq_zero_of_lt hkj]; simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : m-k-2<j)]; simp

theorem V_expand (a m q : ℕ) (ha : a<m) :
    (V a m q:ℤ) = ∑ j ∈ range (m/2+1), corr a m j * (K (m-1) q j:ℤ) := by
  unfold V
  rw [Nat.cast_sum]
  calc
    _ = ∑ k ∈ range a, ∑ j ∈ range (m/2), ((k+1).choose (j+1):ℤ)*((m-k-2).choose j:ℤ) * (K (m-1) q (j+1):ℤ) := by
      apply sum_congr rfl
      intro k hk
      rw [shifted_fixed_range k m q (by have := mem_range.mp hk; omega)]
      push_cast
      rfl
    _ = ∑ j ∈ range (m/2), ∑ k ∈ range a, ((k+1).choose (j+1):ℤ)*((m-k-2).choose j:ℤ) * (K (m-1) q (j+1):ℤ) := sum_comm
    _ = ∑ j ∈ range (m/2), corr a m (j+1)*(K (m-1) q (j+1):ℤ) := by
      apply sum_congr rfl
      intro j hj
      rw [← sum_mul]
      congr 1
      unfold corr
      rw [ite_eq_right (by omega),sum_range_succ']
      simp only [Nat.choose_eq_zero_of_lt (by omega : 0<j+1),Nat.cast_zero,zero_mul,add_zero]
      apply sum_congr rfl
      intro k hk
      rw [show m-(k+1)-1=m-k-2 by omega,show j+1-1=j by omega]
    _ = _ := by rw [sum_range_succ']; simp [corr]

theorem comp_even_fixed (α : Type) [Fintype α] [DecidableEq α] (q : ℕ) (hm : 1<Fintype.card α) :
    Nat.card (Comp α (2*q)) = ∑ j ∈ range (Fintype.card α/2+1),
      (Fintype.card α).choose (2*j)*K (Fintype.card α-1) q j := by
  rw [comp_even,Fin.sum_univ_eq_sum_range (fun j:ℕ => (Fintype.card α).choose (2*j)*(Fintype.card α+(q-j)-1).choose (q-j))]
  calc
    _ = ∑ j ∈ range (q+1), (Fintype.card α).choose (2*j)*K (Fintype.card α-1) q j := by
      apply sum_congr rfl
      intro j hj
      have hjq : j≤q := by have := mem_range.mp hj; omega
      unfold K
      have hs : Fintype.card α+(q-j)-1=q+(Fintype.card α-1)-j := by omega
      congr 1
      calc
        _ = (Fintype.card α+(q-j)-1).choose (Fintype.card α+(q-j)-1-(q-j)) :=
          (Nat.choose_symm (by omega : q-j≤Fintype.card α+(q-j)-1)).symm
        _ = _ := by rw [show Fintype.card α+(q-j)-1-(q-j)=Fintype.card α-1 by omega,hs]
    _ = _ := by
      apply sum_range_eq_of_zeros
      intro j hj
      rcases hj with hj|hj
      · rw [K_zero (by omega) (by omega)]
        simp
      · rw [Nat.choose_eq_zero_of_lt (by omega : Fintype.card α<2*j)]
        simp

theorem lattice_coeff_count (a b c q : ℕ) (h : 0<a+b+c) :
    (Nat.card (Lattice a b c q):ℤ) =
      ∑ j ∈ range ((a+b+c+1)/2+1),
        (((a+b+c+1).choose (2*j):ℤ)-corr a (a+b+c+1) j-corr b (a+b+c+1) j-corr c (a+b+c+1) j) *
          (K (a+b+c) q j:ℤ) := by
  classical
  let m := a+b+c+1
  have hcard : Fintype.card (Aug a b c)=m := by simp [m]; omega
  have hc := comp_even_fixed (Aug a b c) q (by rw [hcard]; dsimp [m]; omega)
  rw [hcard] at hc
  have hp := actual_partition a b c q
  change Nat.card (Comp (Aug a b c) (2*q)) = _ at hp
  have hp' := congrArg (fun n:ℕ => (n:ℤ)) hp
  rw [hc] at hp'
  push_cast at hp'
  change (∑ j ∈ range (m/2+1), (m.choose (2*j):ℤ)*(K (m-1) q j:ℤ)) =
    (Nat.card (Lattice a b c q):ℤ) + (V a m q:ℤ)+(V b m q:ℤ)+(V c m q:ℤ) at hp'
  rw [V_expand a m q (by dsimp [m]; omega),V_expand b m q (by dsimp [m]; omega),V_expand c m q (by dsimp [m]; omega)] at hp'
  change (Nat.card (Lattice a b c q):ℤ) = ∑ j ∈ range (m/2+1),
     ((m.choose (2*j):ℤ)-corr a m j-corr b m j-corr c m j)*(K (m-1) q j:ℤ)
  calc
    _ = (∑ j ∈ range (m/2+1), (m.choose (2*j):ℤ)*(K (m-1) q j:ℤ)) -
        (∑ j ∈ range (m/2+1), corr a m j*(K (m-1) q j:ℤ)) -
        (∑ j ∈ range (m/2+1), corr b m j*(K (m-1) q j:ℤ)) -
        (∑ j ∈ range (m/2+1), corr c m j*(K (m-1) q j:ℤ)) := by linarith
    _ = _ := by
      rw [←sum_sub_distrib,←sum_sub_distrib,←sum_sub_distrib]
      apply sum_congr rfl
      intro j hj
      ring

theorem coeff_independenceHstar (classes : List ℕ) (j : ℕ) :
    (independenceHstar classes).coeff j =
      if j<(classes.sum+1)/2+1 then
        ((((classes.sum+1).choose (2*j):ℤ)-(classes.map fun a=>corr a (classes.sum+1) j).sum:ℤ):ℝ)
      else 0 := by
  have hf (f : ℕ→ℝ) : (∑ k ∈ range ((classes.sum+1)/2+1),monomial k (f k)).coeff j =
    if j<(classes.sum+1)/2+1 then f j else 0 := by
    simp [Polynomial.coeff_monomial,Finsupp.single_apply]
  unfold independenceHstar
  simpa only [Int.cast_sub] using hf (fun k => ((((classes.sum+1).choose (2*k):ℤ)-(classes.map fun a=>corr a (classes.sum+1) k).sum):ℝ))

/-- Ehrhart numerator: the coefficient identity of the series
    sum_q |q I(M) ∩ Z^n| t^q = p(t)/(1-t)^(n+1). -/
def IsEhrhartNumerator (a b c : ℕ) (p : ℝ[X]) : Prop :=
  ∀ q : ℕ, (Nat.card (Lattice a b c q):ℝ) =
    ∑ j ∈ range (p.natDegree+1), p.coeff j*(K (a+b+c) q j:ℝ)

theorem independenceHstar_actual (a b c : ℕ) (h : 0<a+b+c) :
    IsEhrhartNumerator a b c (independenceHstar [a,b,c]) := by
  intro q
  let p := independenceHstar [a,b,c]
  let m := a+b+c+1
  have hc := lattice_coeff_count a b c q h
  have hc' := congrArg (fun x:ℤ => (x:ℝ)) hc
  push_cast at hc'
  have hf (j:ℕ) (hj:j<m/2+1) : p.coeff j =
    ((m.choose (2*j):ℤ)-corr a m j-corr b m j-corr c m j:ℤ) := by
    unfold p
    rw [coeff_independenceHstar]
    simp only [List.sum_cons,List.sum_nil,List.map_cons,List.map_nil,add_zero]
    simp only [show a+(b+c)+1=m by dsimp [m]; omega,ite_eq_left hj]
    push_cast
    ring
  change (Nat.card (Lattice a b c q):ℝ) = ∑ j ∈ range (p.natDegree+1), p.coeff j*(K (a+b+c) q j:ℝ)
  calc
    _ = ∑ j ∈ range (m/2+1), p.coeff j*(K (a+b+c) q j:ℝ) := by
      rw [hc']
      apply sum_congr rfl
      intro j hj
      rw [hf j (mem_range.mp hj)]
      push_cast
      rfl
    _ = _ := by
      apply sum_range_eq_of_zeros
      intro j hj
      rcases hj with hj|hj
      · have hz : p.coeff j=0 := by
          unfold p
          rw [coeff_independenceHstar]
          simp only [List.sum_cons,List.sum_nil,add_zero,show a+(b+c)+1=m by dsimp [m]; omega]
          rw [ite_eq_right (by omega)]
        rw [hz,zero_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]

theorem rankTwoIndependenceCounterexample :
    ∃ p : ℝ[X], IsEhrhartNumerator 3 561 600 p ∧ ¬p.Splits := by
  exact ⟨independenceHstar [3,561,600],independenceHstar_actual _ _ _ (by decide),rankTwoIndependence_not_split⟩

#print axioms independenceHstar_actual
#print axioms rankTwoIndependenceCounterexample
end FerroniIndependence
