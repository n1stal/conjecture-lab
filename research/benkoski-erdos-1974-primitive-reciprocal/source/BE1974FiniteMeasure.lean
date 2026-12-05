module
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace BenkoskiErdos1974
open Finset
open scoped BigOperators Classical
set_option maxHeartbeats 500000

/-- Literal finite product weight on subsets of a ground set. -/
noncomputable def sampleWeight (P : Finset ℕ) (a : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  ∏ p∈P, if p∈S then a p else 1-a p

noncomputable def sampleAvg (P : Finset ℕ) (a : ℕ→ℝ) (f : Finset ℕ→ℝ) : ℝ :=
  ∑ S∈P.powerset, sampleWeight P a S * f S

/-- Canonical indicator; the chosen Decidable instance is internal. -/
noncomputable def eventIndicator (E : Prop) : ℝ := if E then 1 else 0

@[simp] theorem eventIndicator_pos {E : Prop} (h : E) : eventIndicator E = 1 := by
  simp [eventIndicator,h]

@[simp] theorem eventIndicator_neg {E : Prop} (h : ¬E) : eventIndicator E = 0 := by
  simp [eventIndicator,h]

noncomputable def eventProb (P : Finset ℕ) (a : ℕ→ℝ) (E : Finset ℕ→Prop) : ℝ :=
  sampleAvg P a (fun S=>eventIndicator (E S))

theorem sampleWeight_nonneg {P : Finset ℕ} {a : ℕ→ℝ}
    (ha : ∀p∈P,0≤a p ∧ a p≤1) (S : Finset ℕ) : 0≤sampleWeight P a S := by
  unfold sampleWeight
  apply prod_nonneg
  intro p hp
  split <;> linarith [(ha p hp).1,(ha p hp).2]

theorem sampleAvg_congr {P : Finset ℕ} {a : ℕ→ℝ} {f g : Finset ℕ→ℝ}
    (h : ∀ S⊆P, f S = g S) : sampleAvg P a f = sampleAvg P a g := by
  unfold sampleAvg
  apply sum_congr rfl
  intro S hS
  rw [h S (mem_powerset.mp hS)]

theorem sampleAvg_mono {P : Finset ℕ} {a : ℕ→ℝ}
    (ha : ∀p∈P,0≤a p ∧ a p≤1) {f g : Finset ℕ→ℝ}
    (h : ∀S⊆P, f S≤g S) : sampleAvg P a f≤sampleAvg P a g := by
  unfold sampleAvg
  apply sum_le_sum
  intro S hS
  exact mul_le_mul_of_nonneg_left (h S (mem_powerset.mp hS)) (sampleWeight_nonneg ha S)

theorem sampleAvg_add (P : Finset ℕ) (a : ℕ→ℝ) (f g : Finset ℕ→ℝ) :
    sampleAvg P a (fun S=>f S+g S)=sampleAvg P a f+sampleAvg P a g := by
  simp only [sampleAvg,mul_add,sum_add_distrib]

theorem sampleAvg_smul (P : Finset ℕ) (a : ℕ→ℝ) (c : ℝ) (f : Finset ℕ→ℝ) :
    sampleAvg P a (fun S=>c*f S)=c*sampleAvg P a f := by
  unfold sampleAvg
  rw [mul_sum]
  apply sum_congr rfl
  intro S _
  ring

private theorem sampleWeight_insert_absent {P S : Finset ℕ} {p : ℕ}
    (hp : p∉P) (hS : S⊆P) (a : ℕ→ℝ) :
    sampleWeight (insert p P) a S = (1-a p)*sampleWeight P a S := by
  have hn : p∉S := fun h=>hp (hS h)
  simp only [sampleWeight,prod_insert hp,if_neg hn]

private theorem sampleWeight_insert_present {P S : Finset ℕ} {p : ℕ}
    (hp : p∉P) (a : ℕ→ℝ) :
    sampleWeight (insert p P) a (insert p S) = a p * sampleWeight P a S := by
  unfold sampleWeight
  rw [prod_insert hp,if_pos (mem_insert_self p S)]
  congr 1
  apply prod_congr rfl
  intro v hv
  have hne : v≠p := fun e=>hp (e ▸ hv)
  simp [hne]

/-- Each new coordinate contributes the two independent Bernoulli branches. -/
theorem sampleAvg_insert {P : Finset ℕ} {p : ℕ} (hp : p∉P) (a : ℕ→ℝ)
    (f : Finset ℕ→ℝ) :
    sampleAvg (insert p P) a f =
      sampleAvg P a (fun S=>(1-a p)*f S+a p*f (insert p S)) := by
  unfold sampleAvg
  rw [sum_powerset_insert hp]
  calc
    _ = (∑S∈P.powerset, ((1-a p)*sampleWeight P a S)*f S) +
         ∑S∈P.powerset, (a p*sampleWeight P a S)*f (insert p S) := by
      congr 1
      · apply sum_congr rfl
        intro S hS
        rw [sampleWeight_insert_absent hp (mem_powerset.mp hS)]
      · apply sum_congr rfl
        intro S _
        rw [sampleWeight_insert_present hp]
    _ = _ := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro S _
      ring

theorem sampleAvg_one (P : Finset ℕ) (a : ℕ→ℝ) : sampleAvg P a (fun _=>1)=1 := by
  induction P using Finset.induction_on with
  | empty => simp [sampleAvg,sampleWeight]
  | insert p P hp ih =>
    rw [sampleAvg_insert hp]
    calc
      _ = sampleAvg P a (fun _=>1) := sampleAvg_congr (fun _ _=>by ring)
      _ = 1 := ih

theorem sampleAvg_const (P : Finset ℕ) (a : ℕ→ℝ) (c : ℝ) : sampleAvg P a (fun _=>c)=c := by
  simpa only [mul_one,sampleAvg_one] using sampleAvg_smul P a c (fun _=>1)

theorem eventProb_univ (P : Finset ℕ) (a : ℕ→ℝ) : eventProb P a (fun _=>True)=1 := by
  simpa [eventProb] using sampleAvg_one P a

theorem eventProb_mono {P : Finset ℕ} {a : ℕ→ℝ}
    (ha : ∀p∈P,0≤a p ∧ a p≤1) {E F : Finset ℕ→Prop}
    (h : ∀S⊆P,E S→F S) : eventProb P a E≤eventProb P a F := by
  unfold eventProb
  apply sampleAvg_mono ha
  intro S hS
  by_cases hE : E S
  · simp [hE,h S hS hE]
  · by_cases hF : F S <;> simp [hE,hF]

theorem eventProb_compl (P : Finset ℕ) (a : ℕ→ℝ) (E : Finset ℕ→Prop) :
    eventProb P a E + eventProb P a (fun S=>¬E S) = 1 := by
  unfold eventProb
  rw [←sampleAvg_add]
  calc
    _ = sampleAvg P a (fun _=>1) := sampleAvg_congr (fun S _=>by by_cases h : E S <;> simp [h])
    _ = 1 := sampleAvg_one P a

/-- Product probability that every member of a fixed subset occurs. -/
theorem eventProb_inclusion {P L : Finset ℕ} (hL : L⊆P) (a : ℕ→ℝ) :
    eventProb P a (fun S=>L⊆S)=∏p∈L,a p := by
  induction P using Finset.induction_on generalizing L with
  | empty =>
    have h : L=∅ := subset_empty.mp hL
    subst L
    simp [eventProb,sampleAvg,sampleWeight]
  | insert p P hp ih =>
    unfold eventProb at ⊢
    rw [sampleAvg_insert hp]
    by_cases hl : p∈L
    · let L' := L.erase p
      have hL' : L'⊆P := by
        intro v hv
        obtain ⟨hne,hvL⟩:=mem_erase.mp hv
        rcases mem_insert.mp (hL hvL) with e|e
        · exact (hne e).elim
        · exact e
      have hsub : ∀S⊆P, (L⊆insert p S ↔ L'⊆S) := by
        intro S hS
        constructor
        · intro h v hv
          obtain ⟨hne,hvL⟩:=mem_erase.mp hv
          rcases mem_insert.mp (h hvL) with e|e
          · exact (hne e).elim
          · exact e
        · intro h v hv
          by_cases he : v=p
          · simp [he]
          · exact mem_insert_of_mem (h (mem_erase.mpr ⟨he,hv⟩))
      calc
        _ = sampleAvg P a (fun S=>a p*(eventIndicator (L'⊆S))) := by
          apply sampleAvg_congr
          intro S hS
          have hn : ¬L⊆S := fun h=>hp (hS (h hl))
          simp only [eventIndicator_neg hn,zero_mul,mul_zero,zero_add]
          rw [show eventIndicator (L⊆insert p S)=eventIndicator (L'⊆S) from congrArg eventIndicator (propext (hsub S hS))]
        _ = a p * (∏v∈L',a v) := by
          rw [sampleAvg_smul]
          change a p*eventProb P a (fun S=>L'⊆S) = _
          rw [ih hL']
        _ = _ := by
          have he : insert p L'=L := insert_erase hl
          rw [←he,prod_insert (by simp [L'])]
    · have hLP : L⊆P := by
        intro v hv
        rcases mem_insert.mp (hL hv) with e|e
        · exact (hl (e ▸ hv)).elim
        · exact e
      have hsub : ∀S : Finset ℕ, (L⊆insert p S ↔ L⊆S) := by
        intro S
        constructor
        · intro h v hv
          rcases mem_insert.mp (h hv) with e|e
          · exact (hl (e ▸ hv)).elim
          · exact e
        · intro h v hv
          exact mem_insert_of_mem (h hv)
      calc
        _ = sampleAvg P a (fun S=>eventIndicator (L⊆S)) := by
          apply sampleAvg_congr
          intro S _
          simp only [show eventIndicator (L⊆insert p S)=eventIndicator (L⊆S) from congrArg eventIndicator (propext (hsub S))]
          ring
        _ = _ := ih hLP

/-- Union bound for any finite list of events. -/
theorem eventProb_union_le {ι : Type*} (P : Finset ℕ) (a : ℕ→ℝ)
    (ha : ∀p∈P,0≤a p ∧ a p≤1) (T : Finset ι) (E : ι→Finset ℕ→Prop) :
    eventProb P a (fun S=>∃i∈T,E i S) ≤ ∑i∈T,eventProb P a (E i) := by
  classical
  unfold eventProb sampleAvg
  rw [sum_comm]
  apply sum_le_sum
  intro S _
  have hn (i : ι) : 0 ≤ sampleWeight P a S * eventIndicator (E i S) := by
    apply mul_nonneg (sampleWeight_nonneg ha S)
    by_cases h : E i S <;> simp [h]
  by_cases h : ∃i∈T,E i S
  · obtain ⟨i,hi,hE⟩:=h
    simp only [eventIndicator_pos (show ∃j∈T,E j S from ⟨i,hi,hE⟩),mul_one]
    simpa only [eventIndicator_pos hE,mul_one] using Finset.single_le_sum (fun j (_ : j∈T)=>hn j) hi
  · simp only [eventIndicator_neg h,mul_zero]
    exact sum_nonneg (fun i _=>hn i)

/-- Bernoulli count variance bounded by its mean. No external probability API. -/
theorem sampleAvg_card_variance_le (P : Finset ℕ) (a : ℕ→ℝ)
    (ha : ∀p∈P,0≤a p ∧ a p≤1) :
    sampleAvg P a (fun S=>((S.card:ℝ)-(∑p∈P,a p))^2)≤∑p∈P,a p := by
  induction P using Finset.induction_on with
  | empty => simp [sampleAvg,sampleWeight]
  | insert p P hp ih =>
    rw [sum_insert hp,sampleAvg_insert hp]
    have haP : ∀v∈P,0≤a v ∧ a v≤1 := fun v hv=>ha v (mem_insert_of_mem hv)
    have hap := ha p (mem_insert_self p P)
    let μ := ∑v∈P,a v
    calc
      _ = sampleAvg P a (fun S=>((S.card:ℝ)-μ)^2+a p*(1-a p)) := by
        apply sampleAvg_congr
        intro S hS
        have hpS : p∉S := fun h=>hp (hS h)
        rw [card_insert_of_notMem hpS,Nat.cast_add,Nat.cast_one]
        dsimp [μ]
        ring
      _ = sampleAvg P a (fun S=>((S.card:ℝ)-μ)^2)+a p*(1-a p) := by
        rw [sampleAvg_add,sampleAvg_const]
      _ ≤ a p + μ := by
        have h := ih haP
        change sampleAvg P a (fun S=>((S.card:ℝ)-μ)^2)≤μ at h
        nlinarith [sq_nonneg (a p)]

/-- Lower deviation bound for any real threshold t below the mean. -/
theorem eventProb_low_card_le (P : Finset ℕ) (a : ℕ→ℝ)
    (ha : ∀p∈P,0≤a p ∧ a p≤1) (t : ℝ) (ht : t<∑p∈P,a p) :
    eventProb P a (fun S=>(S.card:ℝ)<t) ≤ (∑p∈P,a p)/((∑p∈P,a p)-t)^2 := by
  let μ := ∑p∈P,a p
  have htμ : t<μ := ht
  have hd : 0<(μ-t)^2 := sq_pos_of_pos (sub_pos.mpr htμ)
  have hg : (μ-t)^2*eventProb P a (fun S=>(S.card:ℝ)<t) ≤ μ := by
    unfold eventProb
    rw [←sampleAvg_smul]
    apply le_trans (sampleAvg_mono ha ?_) (sampleAvg_card_variance_le P a ha)
    intro S _
    by_cases h : (S.card:ℝ)<t
    · simp only [eventIndicator_pos h,mul_one]
      change (μ-t)^2 ≤ ((S.card:ℝ)-μ)^2
      nlinarith [mul_nonneg (show 0≤t-(S.card:ℝ) by linarith) (show 0≤2*μ-t-(S.card:ℝ) by linarith)]
    · simp only [eventIndicator_neg h,mul_zero]
      exact sq_nonneg _
  apply (le_div_iff₀ hd).2
  simpa only [mul_comm] using hg

end BenkoskiErdos1974
