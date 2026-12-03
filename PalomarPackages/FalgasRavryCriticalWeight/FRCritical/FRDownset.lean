module

public import FRCritical.FRRising
public import Mathlib.Combinatorics.SetFamily.Compression.Down
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! The elementary edge-isoperimetric bound for a downset, with no unproved
Reimer input. We keep natural logarithms until the final conversion. -/
namespace FalgasRavry
open Finset
variable {α : Type*} [DecidableEq α]

def IsLower (D : Family α) : Prop := ∀ X ∈ D, ∀ Y ⊆ X, Y ∈ D

def total (D : Family α) : ℕ := ∑ X ∈ D, X.card

noncomputable def nlog (x : ℝ) : ℝ := x * Real.log x

lemma bin_chord_left {p : ℝ} (hp : 0 ≤ p) (hph : p ≤ 1/2) :
    (2*p)*Real.log 2 ≤ Real.binEntropy p := by
  have h := Real.strictConcave_binEntropy.concaveOn.2
    (show (0:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show (2:ℝ)⁻¹ ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show 0 ≤ 1 - 2*p by linarith) (show 0 ≤ 2*p by linarith)
    (show (1-2*p) + 2*p = 1 by ring)
  simpa [smul_eq_mul, show 2*p*(2:ℝ)⁻¹ = p by ring] using h

lemma nlog_split {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    nlog a + nlog b + (2*b)*Real.log 2 ≤ nlog (a+b) := by
  rcases eq_or_lt_of_le hb with rfl | hb'
  · simp [nlog]
  have ha : 0 < a := lt_of_lt_of_le hb' hba
  have hc : 0 < a+b := by linarith
  have hch := bin_chord_left (p := b/(a+b)) (by positivity)
    ((div_le_iff₀ hc).mpr (by linarith))
  have hz : 1-b/(a+b) = a/(a+b) := by field_simp; ring
  have hid : (a+b)*Real.binEntropy (b/(a+b)) = nlog (a+b)-nlog a-nlog b := by
    simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hz, Real.negMulLog_def, Real.log_div hb'.ne' hc.ne',
      Real.log_div ha.ne' hc.ne']
    unfold nlog
    field_simp
    ring
  have h := mul_le_mul_of_nonneg_left hch hc.le
  rw [hid] at h
  have hleft : (a+b)*(2*(b/(a+b))*Real.log 2) = (2*b)*Real.log 2 := by
    field_simp
  rw [hleft] at h
  linarith

lemma total_split (D : Family α) (i : α) :
    total D = total (D.nonMemberSubfamily i) + total (D.memberSubfamily i) +
      (D.memberSubfamily i).card := by
  classical
  let T := D.filter (fun X => i ∈ X)
  have hinj : Set.InjOn (fun X : Finset α => X.erase i) (↑T : Set (Finset α)) := by
    intro X hX Y hY h
    have hx := (Finset.mem_filter.mp hX).2
    have hy := (Finset.mem_filter.mp hY).2
    simpa [Finset.insert_erase hx, Finset.insert_erase hy] using congrArg (insert i) h
  have cap : ∑ X ∈ T, X.card = ∑ X ∈ T, ((X.erase i).card+1) := by
    apply Finset.sum_congr rfl
    intro X h
    exact (Finset.card_erase_add_one (Finset.mem_filter.mp h).2).symm
  have eq : (D.memberSubfamily i).card = T.card := Finset.card_image_of_injOn hinj
  have low : total (D.memberSubfamily i) = ∑ X ∈ T, (X.erase i).card := by
    unfold total Finset.memberSubfamily
    exact Finset.sum_image (fun a ha b hb h => hinj ha hb h)
  have allRows := Finset.sum_filter_add_sum_filter_not D (fun X => i ∈ X) (fun X => X.card)
  unfold total
  change (∑ X ∈ T, X.card) + (∑ X ∈ D.nonMemberSubfamily i, X.card) =
    ∑ X ∈ D, X.card at allRows
  change (∑ X ∈ D, X.card) = (∑ X ∈ D.nonMemberSubfamily i, X.card) +
    total (D.memberSubfamily i) + (D.memberSubfamily i).card
  rw [← allRows, cap, Finset.sum_add_distrib, low, eq]
  simp
  omega

private lemma nlog_nat_nonneg (m : ℕ) : 0 ≤ nlog m := by
  by_cases hm : m=0
  · simp [nlog,hm]
  · have : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    exact mul_nonneg (by positivity) (Real.log_nonneg this)

theorem down_total_on (S : Finset α) :
    ∀ D : Family α, IsLower D → (∀ X ∈ D, X ⊆ S) →
      2 * (total D : ℝ) * Real.log 2 ≤ nlog D.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro D _ hs
    have z : total D = 0 := Finset.sum_eq_zero (fun X hX => by
      have e := Finset.subset_empty.mp (hs X hX)
      simp [e])
    simpa [z] using nlog_nat_nonneg D.card
  | @insert i S hi ih =>
    intro D hL hs
    let D₀ := D.nonMemberSubfamily i
    let D₁ := D.memberSubfamily i
    have lower₀ : IsLower D₀ := by
      intro X hX Y hYX
      obtain ⟨hx,hix⟩ := Finset.mem_nonMemberSubfamily.mp hX
      exact Finset.mem_nonMemberSubfamily.mpr ⟨hL _ hx _ hYX, fun h => hix (hYX h)⟩
    have lower₁ : IsLower D₁ := by
      intro X hX Y hYX
      obtain ⟨hx,hix⟩ := Finset.mem_memberSubfamily.mp hX
      exact Finset.mem_memberSubfamily.mpr
        ⟨hL _ hx _ (Finset.insert_subset_insert _ hYX), fun h => hix (hYX h)⟩
    have sup₀ : ∀ X ∈ D₀, X ⊆ S := by
      intro X hX j hj
      obtain ⟨hx,hix⟩ := Finset.mem_nonMemberSubfamily.mp hX
      rcases Finset.mem_insert.mp (hs X hx hj) with rfl | hh
      · exact (hix hj).elim
      · exact hh
    have sub₁ : D₁ ⊆ D₀ := by
      intro X hX
      obtain ⟨hx,hix⟩ := Finset.mem_memberSubfamily.mp hX
      exact Finset.mem_nonMemberSubfamily.mpr
        ⟨hL _ hx _ (Finset.subset_insert _ _), hix⟩
    have l0 := ih D₀ lower₀ sup₀
    have l1 := ih D₁ lower₁ (fun X hX => sup₀ X (sub₁ hX))
    have htot : (total D : ℝ) = (total D₀ : ℝ) + (total D₁ : ℝ) + (D₁.card : ℝ) := by
      exact_mod_cast total_split D i
    have hcard : (D₀.card : ℝ)+(D₁.card : ℝ)= (D.card : ℝ) := by
      exact_mod_cast (show D₀.card + D₁.card = D.card by
        rw [add_comm]; exact Finset.card_memberSubfamily_add_card_nonMemberSubfamily _ _)
    have hspl := nlog_split (a := (D₀.card : ℝ)) (b := (D₁.card : ℝ))
      (by positivity) (by exact_mod_cast Finset.card_le_card sub₁)
    rw [hcard] at hspl
    rw [htot]
    linarith

theorem down_total [Fintype α] (D : Family α) (hD : IsLower D) :
    2 * (total D : ℝ) * Real.log 2 ≤ nlog D.card :=
  down_total_on Finset.univ D hD (fun X _ => Finset.subset_univ X)

end FalgasRavry
