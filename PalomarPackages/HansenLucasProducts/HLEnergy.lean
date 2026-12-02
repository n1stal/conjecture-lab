module
public import HLLift
public import Mathlib.Data.Fintype.Fin

@[expose] public section
namespace HL
open Finset
open scoped BigOperators

set_option maxHeartbeats 1500000

def edgeN (k i j : ℕ) : Prop :=
  i < j ∧ (j < k ∨ (k ≤ j ∧ i+1=j))
instance (k i j : ℕ) : Decidable (edgeN k i j) := inferInstanceAs (Decidable (i < j ∧ (j < k ∨ (k≤j ∧ i+1=j))))

noncomputable def lN (n k : ℕ) (x : ℕ→ℝ) : ℝ :=
  ∑ j ∈ range n, ∑ i ∈ range n, if edgeN k i j then (x i-x j)^2 else 0

noncomputable def qN (n k : ℕ) (x : ℕ→ℝ) : ℝ :=
  ∑ j ∈ range n, ∑ i ∈ range n, if edgeN k i j then (x i+x j)^2 else 0

noncomputable def extend {n : ℕ} (x : Fin n→ℝ) (i : ℕ) : ℝ :=
  if h:i < n then x ⟨i,h⟩ else 0
lemma extend_val {n} (x:Fin n→ℝ) (i:Fin n) : extend x i.val=x i := by simp [extend,i.isLt]

lemma normN_extend {n} (x:Fin n→ℝ) : normN n (extend x)=normSq x := by
  rw [normN,← Fin.sum_univ_eq_sum_range]
  simp [normSq,extend_val]
lemma mass_extend {n} (x:Fin n→ℝ) : mass n (extend x) = ∑ i, x i := by
  rw [mass,← Fin.sum_univ_eq_sum_range]
  simp [extend_val]

lemma lN_extend {n} (k : ℕ) (x : Fin n→ℝ) : lN n k (extend x) = Lform k x := by
  unfold lN Lform
  rw [sum_comm (s:=univ)]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j hj
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  simp [edgeN,kiteEdge,extend_val]

lemma qN_extend {n} (k : ℕ) (x : Fin n→ℝ) : qN n k (extend x) = Qform k x := by
  unfold qN Qform
  rw [sum_comm (s:=univ)]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j hj
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  simp [edgeN,kiteEdge,extend_val]

lemma normN_restrict (n) (x : ℕ→ℝ) : normSq (fun i:Fin n=>x i.val)=normN n x := by
  exact Fin.sum_univ_eq_sum_range (fun i=>x i^2) n
lemma mass_restrict (n) (x : ℕ→ℝ) : (∑ i:Fin n,x i.val)=mass n x :=
  Fin.sum_univ_eq_sum_range x n
lemma lN_restrict (n k) (x:ℕ→ℝ) : Lform k (fun i:Fin n=>x i.val)=lN n k x := by
  unfold Lform lN
  rw [sum_comm (s:=univ)]
  change (∑ j:Fin n, ∑ i:Fin n, if edgeN k i.val j.val then (x i.val-x j.val)^2 else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ=>∑ i:Fin n, if edgeN k i.val j then (x i.val-x j)^2 else 0)]
  apply sum_congr rfl
  intro j hj
  exact Fin.sum_univ_eq_sum_range (fun i:ℕ=>if edgeN k i j then (x i-x j)^2 else 0) n
lemma qN_restrict (n k) (x:ℕ→ℝ) : Qform k (fun i:Fin n=>x i.val)=qN n k x := by
  unfold Qform qN
  rw [sum_comm (s:=univ)]
  change (∑ j:Fin n, ∑ i:Fin n, if edgeN k i.val j.val then (x i.val+x j.val)^2 else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ=>∑ i:Fin n, if edgeN k i.val j then (x i.val+x j)^2 else 0)]
  apply sum_congr rfl
  intro j hj
  exact Fin.sum_univ_eq_sum_range (fun i:ℕ=>if edgeN k i j then (x i+x j)^2 else 0) n

lemma column_energy (n r j : ℕ) (x : ℕ→ℝ) (hj : j < n) (S : ℝ→ℝ) :
    (∑ i ∈ range n, if edgeN (r+1) i j then S (x i-x j) else 0) =
      if j≤r then ∑ i ∈ range j, S (x i-x j) else S (x (j-1)-x j) := by
  by_cases hjr : j≤r
  · rw [ite_eq_left hjr]
    calc
      _ = ∑ i ∈ range n, if i < j then S (x i-x j) else 0 := by
        apply sum_congr rfl
        intro i hi
        have he : edgeN (r+1) i j ↔ i < j := by unfold edgeN; omega
        simp [he]
      _ = _ := by
        rw [← sum_filter]
        congr 1
        ext i
        simp
        omega
  · rw [ite_eq_right hjr]
    calc
      _ = ∑ i ∈ range n, if i=j-1 then S (x i-x j) else 0 := by
        apply sum_congr rfl
        intro i hi
        have he : edgeN (r+1) i j ↔ i=j-1 := by unfold edgeN; omega
        simp [he]
      _ = _ := by simp [sum_ite_eq',show j-1<n by omega]

lemma lN_column (n r j : ℕ) (x : ℕ→ℝ) (hj : j < n) :
    (∑ i ∈ range n, if edgeN (r+1) i j then (x i-x j)^2 else 0) =
      if j≤r then ∑ i ∈ range j, (x i-x j)^2 else (x (j-1)-x j)^2 :=
  column_energy n r j x hj (fun z=>z^2)

lemma tree_energy_lower (n r : ℕ) (hr : r < n) (x : ℕ→ℝ) :
    normN n (inc r x) ≤ lN n (r+1) x := by
  have hsplit : normN n (inc r x) =
      (∑ i ∈ range r,(x i-x r)^2) + (∑ i ∈ range n,if r < i then (x i-x (i-1))^2 else 0) := by
    unfold normN
    calc
      _ = ∑ i ∈ range n, ((if i < r then (x i-x r)^2 else 0) +
          (if r < i then (x i-x (i-1))^2 else 0)) := by
        apply sum_congr rfl
        intro i hi
        by_cases hh : i < r
        · simp [inc,hh,hh.le,not_lt_of_ge hh.le]
        · by_cases hk : r < i
          · simp [inc,hh,hk,not_le_of_gt hk]
          · have heq : i=r := by omega
            subst i
            simp [inc]
      _ = _ := by
        rw [sum_add_distrib,← sum_filter]
        have heq : (range n).filter (fun i=>i < r)=range r := by ext i; simp; omega
        rw [heq]
  have hone : (∑ i ∈ range n, if i=r then ∑ j ∈ range r,(x j-x r)^2 else 0) =
      ∑ j ∈ range r,(x j-x r)^2 := by simp [sum_ite_eq',hr]
  rw [hsplit,← hone,← sum_add_distrib]
  unfold lN
  apply sum_le_sum
  intro j hj
  rw [lN_column n r j x (mem_range.mp hj)]
  by_cases heq : j=r
  · subst j; simp
  · by_cases ht : r < j
    · simp [heq,ht,not_le_of_gt ht]
      ring_nf
      rfl
    · simp [heq,ht,show j≤r by omega]
      exact sum_nonneg (fun _ _=>sq_nonneg _)

lemma lN_shift (n k : ℕ) (x : ℕ→ℝ) (a : ℝ) :
    lN n k (fun i=>x i+a)=lN n k x := by
  unfold lN
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  split_ifs <;> ring

lemma lift_zero_clique (n r : ℕ) (y : ℕ→ℝ) (hy : ∀i≤r,y i=0) {v : ℕ} (hv : v<n) (hvr : v≤r) :
    lift n r y v=0 := by
  by_cases h : v<r
  · rw [lift_leaf y hv h,hy v hvr]
  · have : v=r := by omega
    subst v
    rw [lift_tail y hv le_rfl]
    simp

lemma lift_energy (n r : ℕ) (y : ℕ→ℝ) (hy : ∀i≤r,y i=0) :
    lN n (r+1) (lift n r y)=normN n y := by
  unfold lN normN
  apply sum_congr rfl
  intro j hj
  have hjn := mem_range.mp hj
  rw [lN_column _ _ _ _ hjn]
  by_cases ht : j≤r
  · rw [ite_eq_left ht,hy j ht]
    simp only [zero_pow (by decide : 2 ≠ 0)]
    apply sum_eq_zero
    intro i hi
    have hij : i<j := mem_range.mp hi
    rw [lift_zero_clique n r y hy (by omega : i<n) (by omega : i≤r),lift_zero_clique n r y hy hjn ht]
    ring
  · rw [ite_eq_right ht]
    have h := lift_tail_step y hjn (by omega : r < j)
    rw [show lift n r y (j-1)-lift n r y j = -y j by linarith]
    ring

end HL
