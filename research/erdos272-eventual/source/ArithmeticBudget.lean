/-
Elementary replacement for
Yang's defect-one dynamic program and positive quadratic line surplus.
Uses credited prior summatoryTotient definitions and lower bound.
-/
module
public import Erdos272Prior

@[expose] public section
namespace Erdos272Eventual
open Finset Erdos272Prior

/-- Noncoprime positive-coordinate rectangle. -/
def noncoprimeRect (l r : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 l).product (Icc 1 r)).filter (fun p => ¬ p.1.Coprime p.2)

lemma mem_noncoprimeRect {l r : ℕ} {p : ℕ × ℕ} :
    p ∈ noncoprimeRect l r ↔
      (1 ≤ p.1 ∧ p.1 ≤ l) ∧ (1 ≤ p.2 ∧ p.2 ≤ r) ∧ ¬p.1.Coprime p.2 := by
  rcases p with ⟨a,b⟩
  constructor
  · intro h
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    exact ⟨Finset.mem_Icc.mp ha,Finset.mem_Icc.mp hb,hc⟩
  · rintro ⟨ha,hb,hc⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ha,Finset.mem_Icc.mpr hb⟩,hc⟩

lemma noncoprimeRect_swap (l r : ℕ) :
    (noncoprimeRect l r).image Prod.swap = noncoprimeRect r l := by
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h1,h2,hcop⟩ := mem_noncoprimeRect.mp hq
    exact mem_noncoprimeRect.mpr ⟨h2,h1,fun hc => hcop hc.symm⟩
  · intro hp
    obtain ⟨h1,h2,hcop⟩ := mem_noncoprimeRect.mp hp
    refine Finset.mem_image.mpr ⟨p.swap,?_,by simp⟩
    exact mem_noncoprimeRect.mpr ⟨h2,h1,fun hc => hcop hc.symm⟩

lemma noncoprimeRect_card_comm (l r : ℕ) :
    (noncoprimeRect l r).card = (noncoprimeRect r l).card := by
  rw [← noncoprimeRect_swap l r,Finset.card_image_of_injective _ Prod.swap_injective]

lemma noncoprimeRect_diag (n : ℕ) : noncoprimeRect n n = noncoprimeSquare n := by
  rfl

/-- Rectangular noncoprime count costs at most half the two diagonal counts. -/
theorem twice_noncoprimeRect_card_le (l r : ℕ) :
    2*(noncoprimeRect l r).card ≤
      (noncoprimeRect l l).card+(noncoprimeRect r r).card := by
  classical
  wlog h : l ≤ r generalizing l r
  · have hh := this r l (by omega)
    rw [noncoprimeRect_card_comm r l] at hh
    omega
  have hInter : noncoprimeRect l r ∩ noncoprimeRect r l = noncoprimeRect l l := by
    ext p
    simp only [Finset.mem_inter,mem_noncoprimeRect]
    omega
  have hUnion : noncoprimeRect l r ∪ noncoprimeRect r l ⊆ noncoprimeRect r r := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨h1,h2,hc⟩ := mem_noncoprimeRect.mp hp
      exact mem_noncoprimeRect.mpr ⟨⟨h1.1,h1.2.trans h⟩,h2,hc⟩
    · obtain ⟨h1,h2,hc⟩ := mem_noncoprimeRect.mp hp
      exact mem_noncoprimeRect.mpr ⟨h1,⟨h2.1,h2.2.trans h⟩,hc⟩
  have hcard := Finset.card_union_add_card_inter (noncoprimeRect l r) (noncoprimeRect r l)
  have hu := Finset.card_le_card hUnion
  rw [hInter,← noncoprimeRect_card_comm l r] at hcard
  omega

/-- The coprime square contains the upper coprime triangle and its swap,
with at most the single pair (1,1) shared. -/
theorem twice_totient_le_coprimeSquare_add_one (n : ℕ) :
    2*summatoryTotient n ≤ (coprimeSquare n).card+1 := by
  classical
  let U := upperCoprime n
  let V := U.image Prod.swap
  have hU : U ⊆ coprimeSquare n := by
    intro p hp
    obtain ⟨hb,ha,hcop⟩ := mem_upperCoprime.mp hp
    have ha' := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1,
      (Finset.mem_Icc.mp ha).2.trans (Finset.mem_Icc.mp hb).2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha',hb⟩,hcop.symm⟩
  have hV : V ⊆ coprimeSquare n := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hqProd,hqCop⟩ := Finset.mem_filter.mp (hU hq)
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hqProd
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2,h1⟩,hqCop.symm⟩
  have hInter : U∩V ⊆ ({(1,1)} : Finset (ℕ×ℕ)) := by
    intro p hp
    obtain ⟨hpU,hpV⟩ := Finset.mem_inter.mp hp
    obtain ⟨hb,ha,hcop⟩ := mem_upperCoprime.mp hpU
    obtain ⟨q,hq,heq⟩ := Finset.mem_image.mp hpV
    obtain ⟨hqb,hqa,hqcop⟩ := mem_upperCoprime.mp hq
    have hle : p.1 ≤ p.2 := (Finset.mem_Icc.mp ha).2
    have hge : p.2 ≤ p.1 := by
      rw [←heq]
      exact (Finset.mem_Icc.mp hqa).2
    have hh : p.1 = p.2 := le_antisymm hle hge
    have hone : p.2 = 1 := by
      rw [hh] at hcop
      simpa [Nat.Coprime] using hcop
    apply Finset.mem_singleton.mpr
    exact Prod.ext (hh.trans hone) hone
  have hIntCard := Finset.card_le_card hInter
  have hUnion := Finset.card_le_card (Finset.union_subset hU hV)
  have hcards := Finset.card_union_add_card_inter U V
  have hVcard : V.card = U.card := Finset.card_image_of_injective _ Prod.swap_injective
  have hUcard : U.card = summatoryTotient n := card_upperCoprime n
  simp only [Finset.card_singleton] at hIntCard
  omega

lemma coprime_noncoprime_square_partition (n : ℕ) :
    (coprimeSquare n).card+(noncoprimeSquare n).card=n^2 := by
  classical
  let s := (Icc 1 n : Finset ℕ) ×ˢ (Icc 1 n : Finset ℕ)
  have hs : s.card = n^2 := by simp [s,pow_two]
  have h := Finset.card_filter_add_card_filter_not
    (s := s) (p := fun p : ℕ×ℕ => p.1.Coprime p.2)
  change (s.filter (fun p : ℕ×ℕ => p.1.Coprime p.2)).card +
    (s.filter (fun p : ℕ×ℕ => ¬p.1.Coprime p.2)).card = n^2
  rw [←hs]
  exact h

set_option maxRecDepth 32768 in
/-- Uniform sharp-enough totient inequality; for n≥72 the prior 37/144
quadratic bound implies it. The remaining finite arithmetic table is checked
by ordinary kernel reduction only, not native_decide. -/
theorem summatoryTotient_exact_lower (n : ℕ) :
    n*(n+2) ≤ 4*summatoryTotient n := by
  by_cases hn : 72 ≤ n
  · have hphi := summatoryTotient_lower n
    have hnR : (72 : ℝ) ≤ n := by exact_mod_cast hn
    have hprod := mul_le_mul_of_nonneg_right hnR (Nat.cast_nonneg n : (0:ℝ)≤n)
    apply Nat.cast_le (α := ℝ).mp
    push_cast
    nlinarith only [hphi,hprod]
  · have hn' : n ≤ 71 := by omega
    interval_cases n <;> decide

/-- The global noncoprime rectangle inequality sufficient for defect one. -/
theorem rect_defect_one (l r : ℕ) :
    (noncoprimeRect l r).card+l+r ≤ summatoryTotient l+summatoryTotient r+1 := by
  have hrect := twice_noncoprimeRect_card_le l r
  rw [noncoprimeRect_diag l,noncoprimeRect_diag r] at hrect
  have hdl := twice_totient_le_coprimeSquare_add_one l
  have hdr := twice_totient_le_coprimeSquare_add_one r
  have hpl := coprime_noncoprime_square_partition l
  have hpr := coprime_noncoprime_square_partition r
  have hl := summatoryTotient_exact_lower l
  have hr := summatoryTotient_exact_lower r
  nlinarith only [hrect,hdl,hdr,hpl,hpr,hl,hr]

/-- Positive quadratic reserve, used twice in the complete eventual theorem. -/
theorem rect_quadratic_reserve (l r : ℕ) :
    (summatoryTotient l : ℝ)+(summatoryTotient r : ℝ)
      - (noncoprimeRect l r).card ≥ ((l : ℝ)^2+(r : ℝ)^2)/72-1 := by
  have hrect := twice_noncoprimeRect_card_le l r
  rw [noncoprimeRect_diag l,noncoprimeRect_diag r] at hrect
  have hdl := twice_totient_le_coprimeSquare_add_one l
  have hdr := twice_totient_le_coprimeSquare_add_one r
  have hpl := coprime_noncoprime_square_partition l
  have hpr := coprime_noncoprime_square_partition r
  have hL := summatoryTotient_lower l
  have hR := summatoryTotient_lower r
  have hrectR : 2*((noncoprimeRect l r).card : ℝ) ≤
      (noncoprimeSquare l).card+(noncoprimeSquare r).card := by exact_mod_cast hrect
  have hdlR : 2*(summatoryTotient l : ℝ) ≤ (coprimeSquare l).card+1 := by exact_mod_cast hdl
  have hdrR : 2*(summatoryTotient r : ℝ) ≤ (coprimeSquare r).card+1 := by exact_mod_cast hdr
  have hplR : ((coprimeSquare l).card : ℝ)+(noncoprimeSquare l).card=(l : ℝ)^2 := by exact_mod_cast hpl
  have hprR : ((coprimeSquare r).card : ℝ)+(noncoprimeSquare r).card=(r : ℝ)^2 := by exact_mod_cast hpr
  nlinarith only [hrectR,hdlR,hdrR,hplR,hprR,hL,hR]

end Erdos272Eventual
