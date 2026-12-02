module
public import Probability
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace RandomIndependent
open Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev KSets (V : Type*) [Fintype V] [DecidableEq V] (k:ℕ) :=
  ↥((univ : Finset V).powersetCard k)

theorem ksets_card (k : ℕ) :
    Fintype.card (KSets V k)=(Fintype.card V).choose k := by
  rw [Fintype.card_coe,card_powersetCard,card_univ]

theorem ksets_val_card {k : ℕ} (a : KSets V k) : a.val.card=k :=
  (mem_powersetCard.mp a.property).2

theorem subset_prob_exact (C : Finset V) (k : ℕ) (hC:C.card ≤ k) :
    prob (KSets V k) (fun B=>C⊆B.val)=
      (((Fintype.card V-C.card).choose (k-C.card)):ℝ)/(Fintype.card V).choose k := by
  classical
  have e : {B : KSets V k // C⊆B.val} ≃ ↥(((univ : Finset V).powersetCard k).filter (C⊆·)) :=
    ⟨fun B=>⟨B.val.val,mem_filter.mpr ⟨B.val.property,B.property⟩⟩,
      fun B=>⟨⟨B.val,(mem_filter.mp B.property).1⟩,(mem_filter.mp B.property).2⟩,
      fun _=>rfl,fun _=>rfl⟩
  unfold prob
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,
    card_filter_powersetCard_subset C univ k (subset_univ _) hC,card_univ,ksets_card]

lemma desc_ratio (N a r:ℕ) (hN:0<N)(ha:a ≤ N)(hr:r ≤ N) :
    (a.descFactorial r:ℝ)/(N.descFactorial r:ℝ)  ≤  ((a:ℝ)/N)^r := by
  have hNp: (0:ℝ)<N := by exact_mod_cast hN
  have hdp : (0:ℝ)<N.descFactorial r := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : r ≤ N))
  rw [div_pow]
  apply (div_le_div_iff₀ hdp (pow_pos hNp _)).2
  simp only [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  have hp (x:ℝ) : (∏ _i∈Finset.range r,x)=x^r := by simp
  rw [←hp (N:ℝ),←hp (a:ℝ),←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro i hi; positivity
  · intro i hi
    have hiN:i ≤ N:=by simp at hi;omega
    by_cases hia:i ≤ a
    · rw [Nat.cast_sub hia,Nat.cast_sub hiN]
      have haR:(a:ℝ) ≤ N:=by exact_mod_cast ha
      nlinarith [mul_nonneg (sub_nonneg.mpr haR) (show (0:ℝ) ≤ i by positivity)]
    · have hz:a-i=0:=by omega
      rw [hz,Nat.cast_zero,zero_mul]
      positivity

theorem subset_prob_le (C : Finset V) (k : ℕ) (hN:0<Fintype.card V)
    (hC:C.card ≤ k) (hk:k ≤ Fintype.card V) :
    prob (KSets V k) (fun B=>C⊆B.val) ≤ ((k:ℝ)/Fintype.card V)^C.card := by
  rw [subset_prob_exact C k hC]
  let n:=Fintype.card V
  let j:=C.card
  have hc : (n.choose k:ℝ)>0 := by exact_mod_cast Nat.choose_pos hk
  have hj : (n.choose j:ℝ)>0 := by exact_mod_cast Nat.choose_pos (hC.trans hk)
  have he : (n.choose k:ℝ)*k.choose j=n.choose j*(n-j).choose (k-j) := by
    exact_mod_cast Nat.choose_mul (n:=n) (k:=k) (s:=j) hC
  have hratio : ((n-j).choose (k-j):ℝ)/n.choose k=(k.choose j:ℝ)/n.choose j := by
    apply (div_eq_div_iff hc.ne' hj.ne').mpr; linarith
  change ((n-j).choose (k-j):ℝ)/n.choose k ≤ ((k:ℝ)/n)^j
  rw [hratio,←show (k.descFactorial j:ℝ)/n.descFactorial j=(k.choose j:ℝ)/n.choose j by
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    have hf : (j.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero j
    field_simp]
  exact desc_ratio n k j hN hk (hC.trans hk)

theorem overlap_prob (A : KSets V k) (j : ℕ) (hN:0<Fintype.card V)
    (hj:j ≤ k) (hk:k ≤ Fintype.card V) :
    prob (KSets V k) (fun B=>j ≤ (A.val∩B.val).card) ≤ ((k:ℝ)^2/Fintype.card V)^j := by
  classical
  let I := ↥(A.val.powersetCard j)
  have hfun : ∀ B:KSets V k,j ≤ (A.val∩B.val).card→∃ C:I,C.val⊆B.val := by
    intro B h
    obtain ⟨C,hC,hcard⟩ := exists_subset_card_eq h
    have hCA : C⊆A.val := hC.trans inter_subset_left
    have hCB : C⊆B.val := hC.trans inter_subset_right
    exact ⟨⟨C,mem_powersetCard.mpr ⟨hCA,hcard⟩⟩,hCB⟩
  calc
    _  ≤  prob (KSets V k) (fun B=>∃C:I,C.val⊆B.val) := prob_mono _ _ hfun
    _  ≤  ∑C:I,prob (KSets V k) (fun B=>C.val⊆B.val) := prob_union _
    _  ≤  ∑_C:I,((k:ℝ)/Fintype.card V)^j := by
      apply sum_le_sum
      intro C _
      have hc : C.val.card=j := (mem_powersetCard.mp C.property).2
      simpa only [hc] using subset_prob_le C.val k hN (hc.le.trans hj) hk
    _ = (k.choose j:ℝ)*((k:ℝ)/Fintype.card V)^j := by
      simp only [sum_const,card_univ,nsmul_eq_mul]
      congr 1
      rw [Fintype.card_coe,card_powersetCard,ksets_val_card]
    _  ≤  (k:ℝ)^j*((k:ℝ)/Fintype.card V)^j := by
      apply mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow k j) (by positivity)
    _ = _ := by rw [←mul_pow]; ring_nf

end
end RandomIndependent
