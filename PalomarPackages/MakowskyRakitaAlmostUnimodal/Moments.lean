module
public import Overlap
public import Mathlib.Algebra.Order.Ring.GeomSum
@[expose] public section
namespace RandomIndependent
open Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def μ (n k : ℕ) : ℝ := (n.choose k:ℝ)/(2:ℝ)^(k.choose 2)

def X (k : ℕ) (a : Sample V) : ℝ := indepCount (graphOf a) k

theorem μ_pos {n k : ℕ} (hk:k ≤ n) : 0 < μ n k := by
  unfold μ
  exact div_pos (by exact_mod_cast Nat.choose_pos hk) (by positivity)

theorem X_indicator (k : ℕ) (a:Sample V) :
    X k a=∑ A:KSets V k,indicator ((graphOf a).IsIndepSet (A.val:Set V)) := by
  classical
  have hs : (∑ A:KSets V k,indicator ((graphOf a).IsIndepSet (A.val:Set V))) =
      (((univ : Finset (KSets V k)).filter
        (fun A=>(graphOf a).IsIndepSet (A.val:Set V))).card:ℝ) := by
    calc
      _ = ∑ A:KSets V k,if (graphOf a).IsIndepSet (A.val:Set V) then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro A _
        by_cases h:(graphOf a).IsIndepSet (A.val:Set V) <;> simp [indicator,h]
      _ = _ := Finset.sum_boole (R:=ℝ) (fun A:KSets V k=>(graphOf a).IsIndepSet (A.val:Set V)) univ
  rw [hs]
  unfold X indepCount
  norm_cast
  apply Finset.card_bij (fun A hA=> (⟨A,mem_powersetCard.mpr
    ⟨subset_univ _,(SimpleGraph.mem_indepSetFinset_iff.mp hA).card_eq⟩⟩:KSets V k))
  · intro A hA
    exact mem_filter.mpr ⟨mem_univ _,(SimpleGraph.mem_indepSetFinset_iff.mp hA).isIndepSet⟩
  · intro A hA B hB he
    exact congrArg Subtype.val he
  · intro A hA
    refine ⟨A.val,SimpleGraph.mem_indepSetFinset_iff.mpr
      ⟨(mem_filter.mp hA).2,ksets_val_card A⟩,Subtype.ext rfl⟩

theorem first_event (A : KSets V k) :
    prob (Sample V) (fun a=>(graphOf a).IsIndepSet (A.val:Set V))=1/(2:ℝ)^(k.choose 2) := by
  have he : (fun a : Sample V=>(graphOf a).IsIndepSet (A.val:Set V))=
      (fun a=>Disjoint a.val (within A.val)) := by
    funext a; exact propext (indep_iff_absent a A.val)
  rw [he,absent_prob (within A.val) (within_mono (subset_univ _)),within_card,ksets_val_card]

theorem first_moment (k : ℕ) : avg (X k : Sample V→ℝ)=μ (Fintype.card V) k := by
  have he : (X k : Sample V→ℝ)=fun a=>∑A:KSets V k,
      indicator ((graphOf a).IsIndepSet (A.val:Set V)) := funext (X_indicator k)
  rw [he,avg_sum]
  simp_rw [avg_indicator,first_event]
  simp [μ,div_eq_mul_inv]

theorem joint_event (A B : KSets V k) :
    prob (Sample V) (fun a=>(graphOf a).IsIndepSet (A.val:Set V) ∧
      (graphOf a).IsIndepSet (B.val:Set V))=
      (1/(2:ℝ)^(k.choose 2))^2 * (2:ℝ)^((A.val∩B.val).card.choose 2) := by
  have he : (fun a:Sample V=>(graphOf a).IsIndepSet (A.val:Set V) ∧
      (graphOf a).IsIndepSet (B.val:Set V))=
      (fun a=>Disjoint a.val (within A.val∪within B.val)) := by
    funext a
    simp only [indep_iff_absent,disjoint_union_right]
  rw [he,absent_prob _ (union_subset (within_mono (subset_univ _)) (within_mono (subset_univ _)))]
  have hc := card_union_add_card_inter (within A.val) (within B.val)
  rw [within_inter,within_card,within_card,within_card,ksets_val_card,ksets_val_card] at hc
  have hp : (2:ℝ)^(within A.val∪within B.val).card * (2:ℝ)^((A.val∩B.val).card.choose 2)
      = ((2:ℝ)^(k.choose 2))^2 := by
    rw [←pow_add,←pow_mul,hc]
    congr 1; omega
  field_simp
  nlinarith

theorem square_moment (k : ℕ) :
    avg (fun a:Sample V=>X k a^2)=
      (1/(2:ℝ)^(k.choose 2))^2 *
      ∑ A:KSets V k,∑ B:KSets V k,(2:ℝ)^((A.val∩B.val).card.choose 2) := by
  have he : (fun a:Sample V=>X k a^2)=fun a=>∑ A:KSets V k,∑ B:KSets V k,
      indicator ((graphOf a).IsIndepSet (A.val:Set V) ∧ (graphOf a).IsIndepSet (B.val:Set V)) := by
    funext a
    rw [X_indicator,pow_two,sum_mul]
    simp_rw [mul_sum,indicator_mul]
  rw [he,avg_sum]
  simp_rw [avg_sum,avg_indicator,joint_event,←mul_sum]

theorem geom_le_two (q:ℝ) (hq:0 ≤ q) (hhalf:q ≤ 1/2) (m:ℕ) :
    (∑ i∈range m,q^i) ≤ 2 := by
  have he := geom_sum_mul_neg q m
  have hs : 0 ≤ ∑ i∈range m,q^i := sum_nonneg (fun i _=>pow_nonneg hq _)
  have hm := mul_nonneg hs (show 0 ≤ 1/2-q by linarith)
  nlinarith [pow_nonneg hq m]

theorem fixed_overlap_mean (A:KSets V k) (hN:0<Fintype.card V) (hk:k ≤ Fintype.card V)
    (q:ℝ) (hq:0 ≤ q) (hhalf:q ≤ 1/2)
    (hpow:∀j:ℕ,2 ≤ j→j ≤ k→(2:ℝ)^(j.choose 2)*((k:ℝ)^2/Fintype.card V)^j ≤ q^j) :
    avg (fun B:KSets V k=>(2:ℝ)^((A.val∩B.val).card.choose 2)) ≤ 1+2*q^2 := by
  classical
  have hn : Nonempty (KSets V k) := ⟨A⟩
  let _ := hn
  let term (i:Fin (k-1)) (B:KSets V k) := (2:ℝ)^((i.val+2).choose 2)*
    indicator (i.val+2 ≤ (A.val∩B.val).card)
  have hp : ∀B:KSets V k,(2:ℝ)^((A.val∩B.val).card.choose 2)  ≤
      1+∑ i:Fin (k-1),term i B := by
    intro B
    let j:=(A.val∩B.val).card
    have hjk:j ≤ k := (card_le_card inter_subset_left).trans (ksets_val_card A).le
    change (2:ℝ)^(j.choose 2) ≤ _
    by_cases hj : j ≤ 1
    · have hz:j.choose 2=0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hz,pow_zero]
      have hs : 0 ≤ ∑i:Fin (k-1),term i B := sum_nonneg (fun i _=>mul_nonneg
        (by positivity) (indicator_nonneg _))
      linarith
    · let i:Fin (k-1):=⟨j-2,by omega⟩
      have hi : i.val+2=j := by simp [i]; omega
      have hit : term i B=(2:ℝ)^(j.choose 2) := by simp [term,hi,indicator,j]
      have hs := single_le_sum (f:=fun i:Fin (k-1)=>term i B)
        (fun i _=>mul_nonneg (by positivity) (indicator_nonneg _)) (mem_univ i)
      rw [hit] at hs
      linarith
  calc
    _  ≤  avg (fun B:KSets V k=>1+∑i:Fin (k-1),term i B) := avg_mono _ _ hp
    _ = 1+∑i:Fin (k-1),avg (term i) := by rw [avg_add,avg_const,avg_sum]
    _  ≤  1+∑i:Fin (k-1),q^(i.val+2) := by
      apply add_le_add_right
      apply sum_le_sum
      intro i _
      have hji:i.val+2 ≤ k := by have := i.isLt; omega
      unfold term
      rw [avg_mul,avg_indicator]
      apply (mul_le_mul_of_nonneg_left (overlap_prob A (i.val+2) hN hji hk) (by positivity)).trans
      exact hpow _ (by omega) hji
    _  ≤  _ := by
      simp_rw [pow_add]
      rw [←sum_mul,Fin.sum_univ_eq_sum_range]
      gcongr
      exact geom_le_two q hq hhalf _

theorem variance_bound (k:ℕ) (hN:0<Fintype.card V) (hk:k ≤ Fintype.card V)
    (q:ℝ) (hq:0 ≤ q) (hhalf:q ≤ 1/2)
    (hpow:∀j:ℕ,2 ≤ j→j ≤ k→(2:ℝ)^(j.choose 2)*((k:ℝ)^2/Fintype.card V)^j ≤ q^j) :
    avg (fun a:Sample V=>(X k a-μ (Fintype.card V) k)^2)/
      (μ (Fintype.card V) k)^2 ≤ 2*q^2 := by
  have hnon : Nonempty (Sample V) := ⟨⟨∅,mem_powerset.mpr (empty_subset _)⟩⟩
  let _ := hnon
  rw [variance_identity _ _ (first_moment k),square_moment]
  have hK : (Fintype.card (KSets V k):ℝ) > 0 := by
    rw [ksets_card]; exact_mod_cast Nat.choose_pos hk
  have hsum : (∑ A:KSets V k,∑B:KSets V k,(2:ℝ)^((A.val∩B.val).card.choose 2))  ≤
      (Fintype.card (KSets V k):ℝ)^2*(1+2*q^2) := by
    calc
      _  ≤  ∑ _A:KSets V k,(Fintype.card (KSets V k):ℝ)*(1+2*q^2) := by
        apply sum_le_sum
        intro A _
        have h := fixed_overlap_mean A hN hk q hq hhalf hpow
        unfold avg at h
        simpa only [mul_comm (1+2*q^2)] using (div_le_iff₀ hK).mp h
      _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]; ring
  rw [ksets_card] at hsum
  have hμ := μ_pos hk
  apply (div_le_iff₀ (pow_pos hμ 2)).2
  calc
    _  ≤  (1/(2:ℝ)^(k.choose 2))^2*((Fintype.card V).choose k:ℝ)^2*(1+2*q^2) -
      (μ (Fintype.card V) k)^2 := by
      have h := mul_le_mul_of_nonneg_left hsum (sq_nonneg (1/(2:ℝ)^(k.choose 2)))
      linarith
    _ = _ := by unfold μ; ring

theorem concentration (k:ℕ) (hN:0<Fintype.card V) (hk:k ≤ Fintype.card V)
    (q:ℝ) (hq:0 ≤ q) (hhalf:q ≤ 1/2)
    (hpow:∀j:ℕ,2 ≤ j→j ≤ k→(2:ℝ)^(j.choose 2)*((k:ℝ)^2/Fintype.card V)^j ≤ q^j) :
    prob (Sample V) (fun a=>|X k a-μ (Fintype.card V) k| > μ (Fintype.card V) k/10) ≤ 200*q^2 := by
  have h:=cheb_relative (X k : Sample V→ℝ) _ (μ_pos hk)
  have hV:=variance_bound (V:=V) k hN hk q hq hhalf hpow
  linarith

end
end RandomIndependent
