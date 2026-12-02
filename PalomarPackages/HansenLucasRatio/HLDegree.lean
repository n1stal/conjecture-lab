module
public import HLEnergy
public import Scalar

@[expose] public section
namespace HL
open Finset
open scoped BigOperators
set_option maxHeartbeats 1500000

def rowsN (n k i:ℕ): Finset ℕ := (range n).filter (fun j=>edgeN k i j)
def colsN (n k i:ℕ): Finset ℕ := (range n).filter (fun j=>edgeN k j i)

lemma degree_bound (n k i:ℕ) (hk:2 ≤ k) (_hi:i < n) :
    (rowsN n k i).card+(colsN n k i).card ≤ k := by
  have hd : Disjoint (rowsN n k i) (colsN n k i) := by
    rw [disjoint_left]
    intro j hj hj'
    have h1 : edgeN k i j := (mem_filter.mp hj).2
    have h2 : edgeN k j i := (mem_filter.mp hj').2
    unfold edgeN at h1 h2
    omega
  rw [←card_union_of_disjoint hd]
  by_cases hik:i < k
  · have hsub : rowsN n k i ∪ colsN n k i ⊆ insert k ((range k).erase i) := by
      intro j hj
      simp only [mem_insert,mem_erase,mem_range]
      rcases mem_union.mp hj with h | h
      · have hh : edgeN k i j := (mem_filter.mp h).2
        unfold edgeN at hh
        omega
      · have hh : edgeN k j i := (mem_filter.mp h).2
        unfold edgeN at hh
        omega
    calc
      _ ≤ (insert k ((range k).erase i)).card := card_le_card hsub
      _ ≤ ((range k).erase i).card+1 := card_insert_le _ _
      _ = k := by rw [card_erase_of_mem (mem_range.mpr hik),card_range]; omega
  · have hsub : rowsN n k i ∪ colsN n k i ⊆ {i-1,i+1} := by
      intro j hj
      simp only [mem_insert,mem_singleton]
      rcases mem_union.mp hj with h | h
      · have hh : edgeN k i j := (mem_filter.mp h).2
        unfold edgeN at hh
        omega
      · have hh : edgeN k j i := (mem_filter.mp h).2
        unfold edgeN at hh
        omega
    calc
      _ ≤ ({i-1,i+1}:Finset ℕ).card := card_le_card hsub
      _ ≤ ({i+1}:Finset ℕ).card+1 := card_insert_le _ _
      _ ≤ k := by simpa using hk

lemma sum_row_weight (n k i:ℕ) (a:ℝ) :
    (∑ j ∈ range n,if edgeN k i j then a else 0)=(rowsN n k i).card*a := by
  rw [←sum_filter]; simp [rowsN]
lemma sum_col_weight (n k i:ℕ) (a:ℝ) :
    (∑ j ∈ range n,if edgeN k j i then a else 0)=(colsN n k i).card*a := by
  rw [←sum_filter]; simp [colsN]

lemma qN_bound (n k:ℕ) (hk:2 ≤ k) (x:ℕ→ℝ) : qN n k x ≤ 2*(k:ℝ)*normN n x := by
  unfold qN normN
  calc
    _ ≤ ∑ j ∈ range n,∑ i ∈ range n,if edgeN k i j then (2*x i^2+2*x j^2) else 0 := by
      apply sum_le_sum
      intro j hj
      apply sum_le_sum
      intro i hi
      by_cases he:edgeN k i j
      · simp [he]; nlinarith [sq_nonneg (x i-x j)]
      · simp [he]
    _ = ∑ j ∈ range n,∑ i ∈ range n,((if edgeN k i j then 2*x i^2 else 0)+(if edgeN k i j then 2*x j^2 else 0)) := by
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro i hi
      split_ifs <;> simp
    _ = (∑ i ∈ range n,(rowsN n k i).card*(2*x i^2))+
        (∑ j ∈ range n,(colsN n k j).card*(2*x j^2)) := by
      simp_rw [sum_add_distrib]
      congr 1
      · rw [sum_comm]
        simp only [sum_row_weight]
      · simp only [sum_col_weight]
    _ = ∑ i ∈ range n,((rowsN n k i).card+(colsN n k i).card:ℝ)*(2*x i^2) := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro i hi; ring
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have h : ((rowsN n k i).card:ℝ)+(colsN n k i).card ≤ k := by exact_mod_cast degree_bound n k i hk (mem_range.mp hi)
      nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (x i))]

noncomputable def cliqueTest (k i:ℕ):ℝ:=if i < k then 1 else 0

lemma cliqueTest_norm {n k:ℕ} (hk:k ≤ n) : normN n (cliqueTest k)=(k:ℝ) := by
  unfold normN cliqueTest
  have h : (∑ i ∈ range n,(if i < k then (1:ℝ) else 0)^2)=∑ i ∈ range n,if i < k then (1:ℝ) else 0 := by
    apply sum_congr rfl
    intro i hi; split_ifs <;> norm_num
  rw [h,←sum_filter]
  have he : (range n).filter (fun i=>i < k)=range k := by ext i; simp; omega
  rw [he,sum_const,card_range]
  simp

lemma qCliqueLower {n k:ℕ} (hk:k ≤ n) :
    2*(k:ℝ)*((k:ℝ)-1) ≤ qN n k (cliqueTest k) := by
  unfold qN
  have hcol : ∀j < k,(∑ i ∈ range n,if edgeN k i j then (cliqueTest k i+cliqueTest k j)^2 else 0)=4*(j:ℝ) := by
    intro j hj
    calc
      _ = ∑ i ∈ range n,if i < j then (4:ℝ) else 0 := by
        apply sum_congr rfl
        intro i hi
        have he : edgeN k i j ↔ i < j := by unfold edgeN; omega
        by_cases hij:i < j
        · simp [he,hij,cliqueTest,hj,show i < k by omega]
          norm_num
        · simp [he,hij]
      _ = _ := by
        rw [←sum_filter]
        have he : (range n).filter (fun i=>i < j)=range j := by ext i; simp; omega
        rw [he,sum_const,card_range]
        simp
        ring
  calc
    _ = ∑ j ∈ range k,4*(j:ℝ) := by
      rw [←mul_sum]
      have h:=sumPow1 k
      simp only [ps,pow_one] at h
      rw [sum_add_distrib,sum_const,card_range] at h
      simp at h
      linarith
    _ = ∑ j ∈ range k,∑ i ∈ range n,if edgeN k i j then (cliqueTest k i+cliqueTest k j)^2 else 0 := by
      apply sum_congr rfl
      intro j hj
      exact (hcol j (mem_range.mp hj)).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono hk)
      intro j hj _
      apply sum_nonneg
      intro i hi
      split_ifs
      · positivity
      · exact le_rfl

lemma qr_nonempty_of {n k:ℕ} (hk:0 < k) (hkn:k ≤ n) : (QRatios n k).Nonempty := by
  refine ⟨_, (fun i:Fin n=>cliqueTest k i.val), ?_,rfl⟩
  rw [normN_restrict,cliqueTest_norm hkn]
  exact_mod_cast hk

lemma qIndex_upper_of (n k:ℕ) (hk:2 ≤ k) (hkn:k ≤ n) : qIndex n k ≤ 2*(k:ℝ) := by
  apply csSup_le (qr_nonempty_of (by omega) hkn)
  rintro v ⟨x,hx,rfl⟩
  apply (div_le_iff₀ hx).2
  rw [←qN_extend k x,←normN_extend x]
  exact qN_bound n k hk _

lemma qIndex_lower_of (n k:ℕ) (hk:2 ≤ k) (hkn:k ≤ n) : 2*((k:ℝ)-1) ≤ qIndex n k := by
  let x:Fin n→ℝ := fun i=>cliqueTest k i.val
  have hx : normSq x=(k:ℝ) := by dsimp [x]; rw [normN_restrict,cliqueTest_norm hkn]
  have hxp : 0 < normSq x := by rw [hx]; exact_mod_cast (show 0 < k by omega)
  have hq : (2*((k:ℝ)-1)) ≤ Qform k x / normSq x := by
    apply (le_div_iff₀ hxp).2
    rw [hx]
    change _ ≤ Qform k (fun i:Fin n=>cliqueTest k i.val)
    rw [qN_restrict]
    have h := qCliqueLower (n:=n) hkn
    linarith
  apply hq.trans
  apply le_csSup
  · refine ⟨2*(k:ℝ),?_⟩
    rintro z ⟨y,hy,rfl⟩
    apply (div_le_iff₀ hy).2
    rw [←qN_extend k y,←normN_extend y]
    exact qN_bound n k hk _
  · exact ⟨x,hxp,rfl⟩

end HL
