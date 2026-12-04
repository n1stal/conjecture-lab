module
public import DuffusSandsPoset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace DuffusSands
open scoped BigOperators
universe u
variable {α : Type u} [Fintype α] [DecidableEq α] [PartialOrder α]
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-- Elementary explicit exponential domination of the integer cost. -/
lemma exists_pow_threshold (q : ℝ) (hq : 1 < q) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ d : ℕ, N ≤ d → (d : ℝ) ≤ q^d - 1 := by
  have hz : 0 < q - 1 := sub_pos.mpr hq
  obtain ⟨K,hK⟩ := exists_nat_gt (3 / (q-1)^2 + 1)
  have hK' : 3 / (q-1)^2 < (K:ℝ) := by linarith
  have hKmul : 3 < (K:ℝ)*(q-1)^2 :=
    (div_lt_iff₀ (sq_pos_of_pos hz)).mp hK'
  refine ⟨2*K+2, by omega, ?_⟩
  intro d hd
  let r := d / 2
  have hrK : K ≤ r := by unfold r; omega
  have hr1 : 1 ≤ r := by unfold r; omega
  have hrd : 2*r ≤ d := by unfold r; omega
  have hdr : d ≤ 3*r := by unfold r; omega
  have hrR : 0 ≤ (r:ℝ) := by positivity
  have hrq : 3 ≤ (r:ℝ)*(q-1)^2 :=
    hKmul.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hrK) (sq_nonneg _))
  have hbern : 1+(r:ℝ)*(q-1) ≤ q^r := by
    have h := one_add_mul_le_pow (show -2 ≤ q-1 by linarith) r
    convert h using 1 <;> ring
  have hp : (q^r)^2 ≤ q^d := by
    rw [← pow_mul, Nat.mul_comm r 2]
    exact pow_le_pow_right₀ hq.le hrd
  have hsq : (1+(r:ℝ)*(q-1))^2 ≤ (q^r)^2 := by
    have hnon : 0 ≤ 1+(r:ℝ)*(q-1) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hbern) (show 0 ≤ q^r+1+(r:ℝ)*(q-1) by positivity)]
  have hquad : 3*(r:ℝ) ≤ (r:ℝ)^2*(q-1)^2 := by
    have h := mul_le_mul_of_nonneg_left hrq hrR
    calc
      _ = (r:ℝ)*3 := by ring
      _ ≤ (r:ℝ)*((r:ℝ)*(q-1)^2) := h
      _ = _ := by ring
  have hdR : (d:ℝ) ≤ 3*(r:ℝ) := by exact_mod_cast hdr
  nlinarith [mul_nonneg hrR hz.le]

def predMin (b : α) : Finset α := by
  classical
  exact (minima α).filter (fun a => a < b)

@[simp] lemma mem_predMin {a b : α} :
    a ∈ predMin b ↔ a ∈ minima α ∧ a < b := by
  classical
  simp only [predMin, Finset.mem_filter]

lemma predMin_nonempty {b : α} (hb : b ∉ minima α) : (predMin b).Nonempty := by
  obtain ⟨a,ha,hab⟩ := min_below b
  have hne : a ≠ b := fun h => hb (h ▸ ha)
  exact ⟨a, mem_predMin.mpr ⟨ha, lt_of_le_of_ne hab hne⟩⟩

lemma u_pos (b : α) : 0 < u b :=
  Finset.card_pos.mpr ⟨lowerCone b, mem_containing.mpr
    ⟨lowerCone_lower b, mem_lowerCone.mpr le_rfl⟩⟩

lemma upper_nonminimal {a b : α} (hab : a < b) : b ∉ minima α := by
  intro hb
  exact hab.ne (mem_minima.mp hb a hab.le)

/-- When all minimal predecessors have small surplus, the entire
lower cone is covered by their small upper cones. -/
lemma cone_card_small {b : α} (hb : b ∉ minima α) (N : ℕ)
    (hN : ∀ a ∈ predMin b, delta a < N) :
    (lowerCone b).card ≤ N*(predMin b).card := by
  classical
  have hsub : lowerCone b ⊆ (predMin b).biUnion (fun a => insert a (strictUpper a)) := by
    intro x hx
    obtain ⟨a,ha,hax⟩ := min_below x
    have hab : a ≤ b := hax.trans (mem_lowerCone.mp hx)
    have hne : a ≠ b := fun h => hb (h ▸ ha)
    refine Finset.mem_biUnion.mpr ⟨a, mem_predMin.mpr ⟨ha, lt_of_le_of_ne hab hne⟩, ?_⟩
    by_cases he : x = a
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert.mpr (Or.inr (mem_strictUpper.mpr (lt_of_le_of_ne hax (Ne.symm he))))
  calc
    _ ≤ ((predMin b).biUnion (fun a => insert a (strictUpper a))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ a∈predMin b, (insert a (strictUpper a)).card := Finset.card_biUnion_le
    _ ≤ ∑ _a∈predMin b, N := by
      apply Finset.sum_le_sum
      intro a ha
      have hnot : a ∉ strictUpper a := by simp
      rw [Finset.card_insert_of_notMem hnot]
      have hd := strictUpper_le_delta a
      have h := hN a ha
      omega
    _ = _ := by simp [nsmul_eq_mul, Nat.mul_comm]

lemma many_predecessors_of_small {b : α} (hb : b ∉ minima α)
    (N R : ℕ) (hm : N*2^(N*R) ≤ (ideals α).card)
    (hN : ∀ a∈predMin b, delta a < N) :
    R ≤ (predMin b).card := by
  classical
  obtain ⟨a,ha⟩ := predMin_nonempty hb
  have hbu : u b < N :=
    (u_le_delta (mem_predMin.mp ha).2).trans_lt (hN a ha)
  have hd := cone_card_small hb N hN
  by_contra h
  have hR : (predMin b).card ≤ R := by omega
  have hdR : (lowerCone b).card ≤ N*R :=
    hd.trans (Nat.mul_le_mul_left N hR)
  have hpow : (2:ℕ)^(lowerCone b).card ≤ 2^(N*R) :=
    pow_le_pow_right₀ (by decide : (1:ℕ)≤2) hdR
  have hlt : (ideals α).card < N*2^(N*R) := calc
    _ ≤ u b*2^(lowerCone b).card := ideal_count_bound b
    _ < N*2^(lowerCone b).card := Nat.mul_lt_mul_of_pos_right hbu (by positivity)
    _ ≤ _ := Nat.mul_le_mul_left N hpow
  exact (not_lt_of_ge hm) hlt

/-- The stronger minimal-element charge inequality, obtained by
counting all small-predecessor pairs rather than using real division. -/
lemma charge_bound (q : ℝ) (hq : 1 < q) (N R : ℕ)
    (hN : 1 ≤ N) (hpow : ∀ d : ℕ, N ≤ d → (d:ℝ) ≤ q^d-1)
    (hR : (N:ℝ) ≤ (q-1)*(R:ℝ))
    (hm : N*2^(N*R) ≤ (ideals α).card) :
    (Fintype.card α:ℝ) ≤ ∑ a∈minima α, q^(delta a) := by
  classical
  let H := (minima α).filter (fun a => N ≤ delta a)
  let S := (minima α).filter (fun a => 0 < delta a ∧ delta a < N)
  let BH := H.biUnion strictUpper
  let BS := (Finset.univ \ minima α) \ BH
  have hHsub : H ⊆ minima α := Finset.filter_subset _ _
  have hSsub : S ⊆ minima α := Finset.filter_subset _ _
  have hBHnon : BH ⊆ Finset.univ \ minima α := by
    intro b hb
    obtain ⟨a,ha,hab⟩ := Finset.mem_biUnion.mp hb
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, upper_nonminimal (mem_strictUpper.mp hab)⟩
  have hBSnon : ∀ b∈BS, b ∉ minima α := by
    intro b hb
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).2
  have hBSP : ∀ b∈BS, ∀ a∈predMin b, a ∈ S := by
    intro b hb a ha
    obtain ⟨ham,hab⟩ := mem_predMin.mp ha
    have hpos : 0 < delta a := (u_pos b).trans_le (u_le_delta hab)
    have hlt : delta a < N := by
      by_contra h
      have haH : a ∈ H := Finset.mem_filter.mpr ⟨ham, by omega⟩
      have hbH : b ∈ BH := Finset.mem_biUnion.mpr ⟨a,haH,mem_strictUpper.mpr hab⟩
      exact (Finset.mem_sdiff.mp hb).2 hbH
    exact Finset.mem_filter.mpr ⟨ham,hpos,hlt⟩
  have hBH : (BH.card:ℝ) ≤ ∑ a∈H, ((q^(delta a)-1)) := by
    have hcard : BH.card ≤ ∑ a∈H, delta a :=
      (Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun a _ => strictUpper_le_delta a))
    have hr : (BH.card:ℝ) ≤ ∑ a∈H, (delta a:ℝ) := by exact_mod_cast hcard
    exact hr.trans (Finset.sum_le_sum (fun a ha => hpow _ (Finset.mem_filter.mp ha).2))
  have hpred : ∀ b∈BS, predMin b = S.filter (fun a => a < b) := by
    intro b hb
    ext a
    constructor
    · intro ha
      exact Finset.mem_filter.mpr ⟨hBSP b hb a ha,(mem_predMin.mp ha).2⟩
    · intro ha
      exact mem_predMin.mpr ⟨hSsub (Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩
  have hsum : (∑ b∈BS, (predMin b).card) =
      ∑ a∈S, (BS.filter (fun b => a < b)).card := by
    calc
      _ = ∑ b∈BS, ∑ a∈S, if a<b then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [hpred b hb, ← Finset.sum_filter]
        simp
      _ = ∑ a∈S, ∑ b∈BS, if a<b then 1 else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [← Finset.sum_filter]
        simp
  have hpair : R*BS.card ≤ N*S.card := by
    calc
      _ = ∑ _b∈BS, R := by simp [nsmul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ b∈BS, (predMin b).card := by
        apply Finset.sum_le_sum
        intro b hb
        apply many_predecessors_of_small (hBSnon b hb) N R hm
        intro a ha
        exact (Finset.mem_filter.mp (hBSP b hb a ha)).2.2
      _ = ∑ a∈S, (BS.filter (fun b => a < b)).card := hsum
      _ ≤ ∑ _a∈S, N := by
        apply Finset.sum_le_sum
        intro a ha
        have hsub : BS.filter (fun b => a < b) ⊆ strictUpper a := by
          intro b hb
          exact mem_strictUpper.mpr (Finset.mem_filter.mp hb).2
        exact ((Finset.card_le_card hsub).trans (strictUpper_le_delta a)).trans
          ((Finset.mem_filter.mp ha).2.2.le)
      _ = _ := by simp [nsmul_eq_mul, Nat.mul_comm]
  have hRpos : 0 < (R:ℝ) := by
    have hn : 1≤(N:ℝ) := by exact_mod_cast hN
    have hr : 0≤(R:ℝ) := by positivity
    by_contra h
    have he : (R:ℝ)=0 := by linarith
    rw [he, mul_zero] at hR
    linarith
  have hBS : (BS.card:ℝ) ≤ ∑ a∈S, ((q^(delta a)-1)) := by
    have hp : (R:ℝ)*(BS.card:ℝ) ≤ (N:ℝ)*(S.card:ℝ) := by exact_mod_cast hpair
    have hb : (BS.card:ℝ) ≤ (q-1)*(S.card:ℝ) := by
      apply le_of_mul_le_mul_left _ hRpos
      calc
        _ ≤ (N:ℝ)*(S.card:ℝ) := hp
        _ ≤ ((q-1)*(R:ℝ))*(S.card:ℝ) := mul_le_mul_of_nonneg_right hR (by positivity)
        _ = _ := by ring
    apply hb.trans
    calc
      _ = ∑ _a∈S, (q-1) := by simp [nsmul_eq_mul, mul_comm]; ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a ha
        have hd : 1≤delta a := (Finset.mem_filter.mp ha).2.1
        have hq' : q≤q^(delta a) := by
          simpa using (pow_le_pow_right₀ hq.le hd : q^1≤q^(delta a))
        linarith
  have hdis : Disjoint H S := by
    apply Finset.disjoint_left.mpr
    intro a ha hs
    exact (not_lt_of_ge (Finset.mem_filter.mp ha).2) (Finset.mem_filter.mp hs).2.2
  have hsumex : (∑ a∈H,(q^(delta a)-1)) + (∑ a∈S,(q^(delta a)-1)) ≤
      (∑ a∈minima α,(q^(delta a)-1)) := by
    rw [← Finset.sum_union hdis]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hHsub hSsub)
    intro a ha hin
    have h := one_le_pow₀ hq.le (n := delta a)
    linarith
  have hcard : (Fintype.card α:ℝ) = (minima α).card + (BH.card:ℝ) + BS.card := by
    have h0 : (Finset.univ \ minima α : Finset α).card + (minima α).card =
        Fintype.card α := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have h := Finset.card_le_univ (minima α)
      omega
    have h1 : BS.card + BH.card = (Finset.univ \ minima α : Finset α).card := by
      unfold BS
      rw [Finset.card_sdiff_of_subset hBHnon]
      have h := Finset.card_le_card hBHnon
      omega
    exact_mod_cast (show Fintype.card α = (minima α).card+BH.card+BS.card by omega)
  calc
    _ = (minima α).card + (BH.card:ℝ) + BS.card := hcard
    _ ≤ (minima α).card + (∑ a∈H,(q^(delta a)-1)) + (∑ a∈S,(q^(delta a)-1)) := by linarith
    _ ≤ (minima α).card + (∑ a∈minima α,(q^(delta a)-1)) := by linarith
    _ = _ := by rw [Finset.sum_sub_distrib]; simp [nsmul_eq_mul]

theorem eventual_minima_q (q : ℝ) (hq : 1<q) :
    ∃ M : ℕ, ∀ (α : Type u) [Fintype α] [DecidableEq α] [PartialOrder α],
      M≤(ideals α).card →
      (Fintype.card α:ℝ)*q^((ideals α).card) ≤
        ∑ a∈minima α, (q^2)^(u a) := by
  obtain ⟨N,hN,hpow⟩ := exists_pow_threshold q hq
  obtain ⟨R,hR0⟩ := exists_nat_gt ((N:ℝ)/(q-1)+1)
  have hR' : (N:ℝ)/(q-1)<R := by linarith
  have hRM : (N:ℝ)≤(q-1)*(R:ℝ) := by
    have h := (div_lt_iff₀ (sub_pos.mpr hq)).mp hR'
    simpa [mul_comm] using h.le
  refine ⟨N*2^(N*R), ?_⟩
  intro α _ _ _ hm
  have h := charge_bound (α := α) q hq N R hN hpow hRM hm
  calc
    _ ≤ (∑ a∈minima α,q^(delta a))*q^((ideals α).card) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      rw [← pow_add, ← pow_mul, Nat.add_comm (delta a), ← minimal_balance ha]

/-- Actual full order-ideal family, with absolute threshold depending
only on the base, not on its poset, ground size, or lattice rank. -/
theorem eventual_poset (c : ℝ) (hc : 1<c) :
    ∃ M : ℕ, ∀ (α : Type u) [Fintype α] [DecidableEq α] [PartialOrder α],
      M≤(ideals α).card →
      (Fintype.card α:ℝ)*c^(((ideals α).card:ℝ)/2) ≤
        ∑ a:α, c^(u a) := by
  let q : ℝ := c^(1/2:ℝ)
  have hq : 1<q := Real.one_lt_rpow hc (by norm_num)
  have hc0 : 0≤c := by linarith
  have hq2 : q^2=c := by
    unfold q
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0]
    norm_num
  obtain ⟨M,hM⟩ := eventual_minima_q.{u} q hq
  refine ⟨M, ?_⟩
  intro α _ _ _ hm
  have h := hM α hm
  have he : q^((ideals α).card)=c^(((ideals α).card:ℝ)/2) := by
    unfold q
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0]
    congr 1
    ring
  rw [he,hq2] at h
  exact h.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
    intro a ha hn
    positivity))

#print axioms charge_bound
#print axioms eventual_minima_q
#print axioms eventual_poset
end DuffusSands
end
