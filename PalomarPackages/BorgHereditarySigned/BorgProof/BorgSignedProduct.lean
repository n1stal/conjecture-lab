module

public import BorgProof.BorgCrossFrobenius
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-! Exact finite rational product projections for arbitrary k-coloured words.
The Hamming operator here is the actual adjacency-averaging kernel, not an
axiomatized spectral inequality. Source-only draft pending serial verification. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped BigOperators

namespace BorgSigned
namespace Product

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev Ker (κ : Type*) := κ → κ → ℚ
abbrev Word (α κ : Type*) := α → κ

def q (κ : Type*) [Fintype κ] : ℚ := Fintype.card κ

def delta (a b : κ) : ℚ := if a = b then 1 else 0

def avg (_ _ : κ) : ℚ := (q κ)⁻¹

def center (a b : κ) : ℚ := delta a b - avg a b

def different (a b : κ) : ℚ :=
  avg a b - (q κ - 1)⁻¹ * center a b

def compose {ι : Type*} [Fintype ι] (K L : Ker ι) : Ker ι :=
  fun a b => ∑ c : ι, K a c * L c b

def tensor (K : α → Ker κ) : Ker (Word α κ) :=
  fun x y => ∏ i : α, K i (x i) (y i)

def project (T : Finset α) : Ker (Word α κ) :=
  tensor (fun i => if i ∈ T then center else avg)

def condition (A : Finset α) : Ker (Word α κ) :=
  tensor (fun i => if i ∈ A then delta else avg)

def hamming : Ker (Word α κ) := tensor (fun _ => different)

lemma q_pos (hq : (2:ℚ) ≤ q κ) : 0 < q κ := by linarith
lemma q_nonzero (hq : (2:ℚ) ≤ q κ) : q κ ≠ 0 := ne_of_gt (q_pos hq)
lemma q_more_pos (hq : (2:ℚ) ≤ q κ) : 0 < q κ - 1 := by linarith

lemma delta_comp (L : Ker κ) : compose delta L = L := by
  funext a b
  simp [compose,delta,ite_mul]

lemma comp_delta (L : Ker κ) : compose L delta = L := by
  funext a b
  simp [compose,delta,mul_ite,eq_comm]

lemma comp_sub_left {ι : Type*} [Fintype ι] (K L R : Ker ι) :
    compose (fun x y => K x y - L x y) R =
      fun x y => compose K R x y - compose L R x y := by
  funext x y
  simp [compose,sub_mul,Finset.sum_sub_distrib]

lemma comp_sub_right {ι : Type*} [Fintype ι] (K L R : Ker ι) :
    compose K (fun x y => L x y - R x y) =
      fun x y => compose K L x y - compose K R x y := by
  funext x y
  simp [compose,mul_sub,Finset.sum_sub_distrib]

lemma comp_scale_left {ι : Type*} [Fintype ι] (c : ℚ) (K L : Ker ι) :
    compose (fun x y => c * K x y) L =
      fun x y => c * compose K L x y := by
  funext x y
  simp [compose,mul_assoc,Finset.mul_sum]

lemma avg_idem (hq : (2:ℚ) ≤ q κ) :
    compose (avg : Ker κ) avg = avg := by
  funext a b
  simp only [compose,avg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change q κ * ((q κ)⁻¹ * (q κ)⁻¹) = (q κ)⁻¹
  field_simp [q_nonzero hq]

lemma center_avg (hq : (2:ℚ) ≤ q κ) :
    compose (center : Ker κ) avg = fun _ _ => 0 := by
  unfold center
  rw [comp_sub_left,delta_comp,avg_idem hq]
  simp

lemma avg_center (hq : (2:ℚ) ≤ q κ) :
    compose (avg : Ker κ) center = fun _ _ => 0 := by
  unfold center
  rw [comp_sub_right,comp_delta,avg_idem hq]
  simp

lemma center_idem (hq : (2:ℚ) ≤ q κ) :
    compose (center : Ker κ) center = center := by
  conv_lhs => unfold center
  rw [comp_sub_left,delta_comp,comp_sub_right,comp_delta,avg_idem hq]
  funext a b
  unfold center
  ring

lemma different_avg (hq : (2:ℚ) ≤ q κ) :
    compose (different : Ker κ) avg = avg := by
  unfold different
  rw [comp_sub_left,avg_idem hq,comp_scale_left,center_avg hq]
  simp

lemma different_center (hq : (2:ℚ) ≤ q κ) :
    compose (different : Ker κ) center =
      fun a b => (-(q κ - 1)⁻¹) * center a b := by
  unfold different
  rw [comp_sub_left,avg_center hq,comp_scale_left,center_idem hq]
  funext a b
  ring

lemma different_value (hq : (2:ℚ) ≤ q κ) (a b : κ) :
    different a b = if a = b then 0 else (q κ - 1)⁻¹ := by
  have hp := q_nonzero hq
  have h1 : q κ - 1 ≠ 0 := ne_of_gt (q_more_pos hq)
  by_cases h : a = b
  · simp only [different,center,delta,avg,h,ite_true]
    field_simp
    ring
  · simp only [different,center,delta,avg,h,ite_false,zero_sub]
    field_simp
    ring

lemma tensor_comp (K L : α → Ker κ) :
    compose (tensor K) (tensor L) =
      tensor (fun i => compose (K i) (L i)) := by
  funext x z
  calc
    compose (tensor K) (tensor L) x z =
        ∑ y : Word α κ, ∏ i : α, K i (x i) (y i) * L i (y i) (z i) := by
      unfold compose tensor
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.prod_mul_distrib]
    _ = ∏ i : α, ∑ a : κ, K i (x i) a * L i a (z i) :=
      (Fintype.prod_sum (fun i a => K i (x i) a * L i a (z i))).symm
    _ = tensor (fun i => compose (K i) (L i)) x z := rfl

lemma project_same (hq : (2:ℚ) ≤ q κ) (T : Finset α) :
    compose (project (κ:=κ) T) (project T) = project T := by
  unfold project
  rw [tensor_comp]
  congr 1
  funext i
  by_cases hi : i ∈ T
  · simp [hi,center_idem hq]
  · simp [hi,avg_idem hq]

lemma project_disjoint (hq : (2:ℚ) ≤ q κ) (T S : Finset α) (h : T ≠ S) :
    compose (project (κ:=κ) T) (project S) = fun _ _ => 0 := by
  obtain ⟨i,hi⟩ : ∃ i : α, ¬ (i ∈ T ↔ i ∈ S) := by
    by_contra hn
    apply h
    ext i
    by_contra h'
    exact hn ⟨i,h'⟩
  unfold project
  rw [tensor_comp]
  funext x y
  unfold tensor
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  by_cases ht : i ∈ T <;> by_cases hs : i ∈ S
  · exact (hi (by simp [ht,hs])).elim
  · simp [ht,hs,center_avg hq]
  · simp [ht,hs,avg_center hq]
  · exact (hi (by simp [ht,hs])).elim

lemma condition_project (hq : (2:ℚ) ≤ q κ) (A T : Finset α) :
    compose (condition (κ:=κ) A) (project T) =
      if T ⊆ A then project T else fun _ _ => 0 := by
  by_cases h : T ⊆ A
  · simp only [h,ite_true]
    unfold condition project
    rw [tensor_comp]
    congr 1
    funext i
    by_cases ht : i ∈ T
    · simp [ht,h ht,delta_comp]
    · by_cases ha : i ∈ A
      · simp [ht,ha,delta_comp]
      · simp [ht,ha,avg_idem hq]
  · simp only [h,ite_false]
    obtain ⟨i,ht,ha⟩ : ∃ i ∈ T, i ∉ A := by
      by_contra hn
      apply h
      intro i ht
      by_contra ha
      exact hn ⟨i,ht,ha⟩
    unfold condition project
    rw [tensor_comp]
    funext x y
    unfold tensor
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ht,ha,avg_center hq])

lemma project_symmetric (T : Finset α) :
    BorgCross.Frob.Symm (project (κ:=κ) T) := by
  intro x y
  unfold project tensor
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i ∈ T <;> simp [h,center,delta,avg,eq_comm]

lemma product_delta (x y : Word α κ) :
    (∏ i : α, delta (x i) (y i)) = delta x y := by
  by_cases h : x = y
  · subst y
    simp [delta]
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hn
      apply h
      funext i
      by_contra hi
      exact hn ⟨i,hi⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [delta,hi])]
    simp [delta,h]

lemma project_partition (x y : Word α κ) :
    (∑ T : Finset α, project T x y) = delta x y := by
  calc
    (∑ T : Finset α, project T x y) =
        ∑ T : Finset α, (∏ i ∈ T, center (x i) (y i)) *
          (∏ i ∈ Tᶜ, avg (x i) (y i)) := by
      apply Finset.sum_congr rfl
      intro T _
      unfold project tensor
      simp only [ite_apply]
      rw [Finset.prod_ite]
      simp [Finset.filter_univ_mem,Finset.compl_eq_univ_sdiff,Finset.sdiff_eq_filter]
    _ = ∏ i : α, (center (x i) (y i) + avg (x i) (y i)) :=
      (Fintype.prod_add (fun i => center (x i) (y i))
        (fun i => avg (x i) (y i))).symm
    _ = delta x y := by
      simp only [center,sub_add_cancel]
      exact product_delta x y

lemma hamming_project (hq : (2:ℚ) ≤ q κ) (T : Finset α) :
    compose (hamming (α:=α) (κ:=κ)) (project T) =
      fun x y => (-(q κ - 1)⁻¹)^T.card * project T x y := by
  unfold hamming project
  rw [tensor_comp]
  funext x y
  unfold tensor
  have he (i : α) :
      compose (different : Ker κ) (if i ∈ T then center else avg) (x i) (y i) =
        (if i ∈ T then -(q κ - 1)⁻¹ else 1) *
          (if i ∈ T then center else avg) (x i) (y i) := by
    by_cases hi : i ∈ T
    · simp [hi,different_center hq]
    · simp [hi,different_avg hq]
  simp_rw [he,Finset.prod_mul_distrib]
  rw [Fintype.prod_ite_mem,Finset.prod_const]

lemma hamming_off_zero (hq : (2:ℚ) ≤ q κ) (x y : Word α κ)
    (h : ∃ i, x i = y i) : hamming x y = 0 := by
  obtain ⟨i,hi⟩ := h
  unfold hamming tensor
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  change different (x i) (y i)=0
  rw [different_value hq]
  simp [hi]

lemma condition_value (A : Finset α) (x y : Word α κ) :
    condition A x y =
      if ∀ i ∈ A, x i = y i then ((q κ)⁻¹) ^ (Fintype.card α - A.card) else 0 := by
  by_cases h : ∀ i ∈ A, x i = y i
  · rw [ite_eq_left h]
    unfold condition tensor
    have he (i : α) : (if i ∈ A then delta else avg) (x i) (y i) =
        if i ∈ A then 1 else (q κ)⁻¹ := by
      by_cases hi : i ∈ A
      · simp [hi,delta,h i hi]
      · simp [hi,avg]
    simp_rw [he]
    rw [Finset.prod_ite]
    simp [Finset.filter_univ_mem,Finset.compl_eq_univ_sdiff,
      Finset.sdiff_eq_filter,Finset.card_sdiff,Finset.prod_const]
    rw [←Finset.sdiff_eq_filter,Finset.card_sdiff_of_subset (Finset.subset_univ A),Finset.card_univ]
  · rw [ite_eq_right h]
    obtain ⟨i,hi,hn⟩ : ∃ i ∈ A, x i ≠ y i := by
      by_contra hn'
      apply h
      intro i hi
      by_contra hn
      exact hn' ⟨i,hi,hn⟩
    unfold condition tensor
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi,delta,hn]

lemma condition_rowsum (hq : (2:ℚ) ≤ q κ) (A : Finset α) (x : Word α κ) :
    ∑ y : Word α κ, condition A x y = 1 := by
  unfold condition tensor
  rw [← Fintype.prod_sum]
  apply Finset.prod_eq_one
  intro i _
  by_cases hi : i ∈ A
  · simp [hi,delta]
  · simp only [hi,ite_false,avg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change q κ * (q κ)⁻¹ = 1
    exact mul_inv_cancel₀ (q_nonzero hq)

lemma hamming_rowsum (hq : (2:ℚ) ≤ q κ) (x : Word α κ) :
    ∑ y : Word α κ, hamming x y = 1 := by
  unfold hamming tensor
  rw [← Fintype.prod_sum]
  apply Finset.prod_eq_one
  intro i _
  have h0 : ∑ b : κ, avg (x i) b = 1 := by
    simp only [avg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change q κ * (q κ)⁻¹ = 1
    exact mul_inv_cancel₀ (q_nonzero hq)
  have h1 : ∑ b : κ, delta (x i) b = 1 := by simp [delta]
  simp only [different,center,Finset.sum_sub_distrib,←Finset.mul_sum,h0,h1]
  ring

lemma project_depends (T : Finset α) (x y : Word α κ)
    (hxy : ∀ i ∈ T, x i = y i) (z : Word α κ) :
    project T x z = project T y z := by
  unfold project tensor
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ T
  · simp [hi,hxy i hi]
  · simp [hi,avg]

end Product
end BorgSigned
