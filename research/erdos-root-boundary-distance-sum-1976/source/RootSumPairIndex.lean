module
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Real.Basic

@[expose] public section
namespace Erdos1976RootSum
open Finset
open scoped BigOperators

/-- Products over each distinct unordered index pair exactly once. -/
def pairProd {n : ℕ} {M : Type*} [CommMonoid M] (f : Fin n→Fin n→M) : M :=
  ∏ i, ∏ j∈Finset.Ioi i, f i j

theorem pairProd_mul {n : ℕ} {M : Type*} [CommMonoid M] (f g : Fin n→Fin n→M) :
    pairProd (fun i j=>f i j*g i j) = pairProd f*pairProd g := by
  simp [pairProd,Finset.prod_mul_distrib]

theorem pairProd_congr {n : ℕ} {M : Type*} [CommMonoid M] (f g : Fin n→Fin n→M)
    (h : ∀ i j,i<j→f i j=g i j) : pairProd f=pairProd g := by
  apply Finset.prod_congr rfl
  intro i hi
  apply Finset.prod_congr rfl
  intro j hj
  exact h i j (Finset.mem_Ioi.mp hj)

theorem pairProd_nonneg {n : ℕ} (f : Fin n→Fin n→ℝ)
    (h : ∀ i j,i<j→0≤f i j) : 0≤pairProd f := by
  unfold pairProd
  exact prod_nonneg fun i _=>prod_nonneg fun j hj=>h i j (Finset.mem_Ioi.mp hj)

theorem pairProd_pos {n : ℕ} (f : Fin n→Fin n→ℝ)
    (h : ∀ i j,i<j→0<f i j) : 0<pairProd f := by
  unfold pairProd
  exact prod_pos fun i _=>prod_pos fun j hj=>h i j (Finset.mem_Ioi.mp hj)

theorem pairProd_mono {n : ℕ} (f g : Fin n→Fin n→ℝ)
    (h0 : ∀ i j,i<j→0≤f i j) (h : ∀ i j,i<j→f i j≤g i j) : pairProd f≤pairProd g := by
  unfold pairProd
  apply Finset.prod_le_prod₀
  · exact fun i _=>prod_nonneg fun j hj=>h0 i j (mem_Ioi.mp hj)
  · intro i hi
    exact prod_le_prod₀ (fun j hj=>h0 i j (mem_Ioi.mp hj))
      (fun j hj=>h i j (mem_Ioi.mp hj))

/-- Separate an ordered double product into diagonal and both directions
of each strict pair. -/
theorem prod_all_split {n : ℕ} {M : Type*} [CommMonoid M] (f : Fin n→Fin n→M) :
    (∏ i,∏ j,f i j)=(∏ i,f i i)*pairProd (fun i j=>f i j*f j i) := by
  classical
  have hsplit (i : Fin n) :
      (univ:Finset (Fin n)).erase i=Iio i∪Ioi i := by
    ext j
    simp only [mem_erase,mem_univ,and_true,mem_union,mem_Iio,mem_Ioi]
    exact ne_iff_lt_or_gt
  have hdis (i : Fin n) : Disjoint (Iio i) (Ioi i) := by
    rw [disjoint_left]
    intro j hj hj'
    exact (not_lt_of_ge (mem_Iio.mp hj).le) (mem_Ioi.mp hj')
  have hrow (i : Fin n) : (∏ j,f i j)=f i i*(∏ j∈Iio i,f i j)*(∏ j∈Ioi i,f i j) := by
    rw [←mul_prod_erase univ (f i) (mem_univ i),hsplit,prod_union (hdis i)]
    rw [mul_assoc]
  simp_rw [hrow,prod_mul_distrib]
  have hswap :
      (∏ i,∏ j∈Iio i,f i j)=(∏ i,∏ j∈Ioi i,f j i) := by
    apply prod_comm'
    intro i j
    simp
  rw [hswap,pairProd]
  simp_rw [prod_mul_distrib]
  ac_rfl

/-- Each index contributes one radial factor in each of its n−1 pairs. -/
theorem pairProd_radial {n : ℕ} {M : Type*} [CommMonoid M] (r : Fin n→M) :
    pairProd (fun i j=>r i*r j)=∏ i,r i^(n-1) := by
  classical
  let f : Fin n→Fin n→M := fun i j=>if i=j then 1 else r i
  have h := prod_all_split f
  have hD : (∏ i,f i i)=1 := by simp [f]
  have hP : pairProd (fun i j=>f i j*f j i)=pairProd (fun i j=>r i*r j) :=
    pairProd_congr _ _ (fun i j hij=>by simp [f,hij.ne,hij.ne'])
  have hR (i : Fin n) : (∏ j,f i j)=r i^(n-1) := by
    rw [←mul_prod_erase univ (f i) (mem_univ i)]
    simp only [f,ite_eq_left rfl,one_mul]
    have hE : (∏ j∈(univ:Finset (Fin n)).erase i, if i=j then 1 else r i)=
        ∏ j∈(univ:Finset (Fin n)).erase i,r i :=
      prod_congr rfl fun j hj=>ite_eq_right (ne_of_mem_erase hj).symm
    rw [hE,prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  rw [hD,one_mul,hP] at h
  simpa only [hR] using h.symm

theorem pairProd_eq_subtype {n : ℕ} {M : Type*} [CommMonoid M]
    (f : Fin n→Fin n→M) :
    pairProd f = ∏ p : {p : Fin n×Fin n // p.1<p.2},f p.val.1 p.val.2 := by
  classical
  let s := (univ:Finset (Fin n×Fin n)).filter (fun p=>p.1<p.2)
  have hs : ∀ p : Fin n×Fin n,p∈s↔p.1∈(univ:Finset (Fin n))∧p.2∈Ioi p.1 :=
    fun p=>by simp [s]
  rw [pairProd,←prod_finset_product' s univ Ioi hs]
  apply prod_subtype
  intro p
  simp [s]

end Erdos1976RootSum
