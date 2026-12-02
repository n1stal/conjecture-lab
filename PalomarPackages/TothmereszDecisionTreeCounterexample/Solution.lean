module
public import Negative
@[expose] public section
namespace HypergraphActivities

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem first_active {n m : ℕ} (G : Graph n (m+1)) (h : HTree (m+1)) (o : Equiv.Perm (Fin (m+1))) :
    internalActive G h (ctBefore o) (o 0) ∧ externalActive G h (ctBefore o) (o 0) := by
  constructor <;> intro f hf <;> simp [ctBefore] at hf

theorem previous_second (o : Equiv.Perm (Fin 4)) (f : Fin 4) (hf : ctBefore o f (o 1)) : f = o 0 := by
  simp only [ctBefore, Equiv.symm_apply_apply] at hf
  have h0 : o.symm f = 0 := by
    apply Fin.eq_of_val_eq
    change (o.symm f).val < (1 : Fin 4).val at hf
    omega
  rw [←h0, Equiv.apply_symm_apply]

theorem four_cases (e : Fin 4) : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by
  have : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  exact this e

theorem no_compatible_order : ¬ ∃ F : HTree 4 → Equiv.Perm (Fin 4),
    ctCompatible G F ∧ realizesEmbedding G rot base F := by
  rintro ⟨F,hc,hr⟩
  have ha := first_active G (ht TA) (F (ht TA))
  have hrA := hr TA jaeger_A
  have hrB := hr TB jaeger_B
  have hrC := hr TC jaeger_C
  have hrootA : F (ht TA) 0 = 1 := by
    rcases four_cases (F (ht TA) 0) with h0|h1|h2|h3
    · exact False.elim (emb_A0 ((hrA 0).2.mp (h0 ▸ ha.2)))
    · exact h1
    · exact False.elim (emb_A2 ((hrA 2).1.mp (h2 ▸ ha.1)))
    · exact False.elim (emb_A3 ((hrA 3).1.mp (h3 ▸ ha.1)))
  have hrootB : F (ht TB) 0 = 1 := by
    rw [← hrootA]
    exact (hc (ht TA) (ht TB) hA hB 0 (by intro j hj; exact False.elim (Fin.not_lt_zero _ hj))).symm
  have hrootC : F (ht TC) 0 = 1 := by
    rw [← hrootA]
    exact (hc (ht TA) (ht TC) hA hC 0 (by intro j hj; exact False.elim (Fin.not_lt_zero _ hj))).symm
  have hAB : F (ht TA) 1 = F (ht TB) 1 := by
    apply hc (ht TA) (ht TB) hA hB 1
    intro j hj
    have hj0 : j = 0 := by
      apply Fin.eq_of_val_eq
      change j.val < (1 : Fin 4).val at hj
      omega
    subst j
    rw [hrootA,hrootB]
    exact ⟨rfl,by decide⟩
  have hAC : F (ht TA) 1 = F (ht TC) 1 := by
    apply hc (ht TA) (ht TC) hA hC 1
    intro j hj
    have hj0 : j = 0 := by
      apply Fin.eq_of_val_eq
      change j.val < (1 : Fin 4).val at hj
      omega
    subst j
    rw [hrootA,hrootC]
    exact ⟨rfl,by decide⟩
  rcases four_cases (F (ht TA) 1) with h0|h1|h2|h3
  · have hB1 : F (ht TB) 1 = 0 := hAB.symm.trans h0
    have hact : externalActive G (ht TB) (ctBefore (F (ht TB))) 0 := by
      intro f hf
      rw [←hB1] at hf
      have he := previous_second (F (ht TB)) f hf
      rw [hrootB] at he
      subst f
      exact no_B10
    exact emb_B0 ((hrB 0).2.mp hact)
  · have he : F (ht TA) 1 = F (ht TA) 0 := h1.trans hrootA.symm
    exact (by decide : (1 : Fin 4) ≠ 0) ((F (ht TA)).injective he)
  · have hact : internalActive G (ht TA) (ctBefore (F (ht TA))) 2 := by
      intro f hf
      rw [←h2] at hf
      have he := previous_second (F (ht TA)) f hf
      rw [hrootA] at he
      subst f
      exact no_A21
    exact emb_A2 ((hrA 2).1.mp hact)
  · have hC1 : F (ht TC) 1 = 3 := hAC.symm.trans h3
    have hact : externalActive G (ht TC) (ctBefore (F (ht TC))) 3 := by
      intro f hf
      rw [←hC1] at hf
      have he := previous_second (F (ht TC)) f hf
      rw [hrootC] at he
      subst f
      exact no_C13
    exact emb_C3 ((hrC 3).2.mp hact)

/-- Negative answer to L. Tóthmérész, EJC 33(4) (2026), P4.7, Problem 62.
The connected incidence graph has five violet and four emerald nodes.  Even order families
that merely satisfy necessary prefix consistency of a decision tree cannot realize its
emerald embedding activity sets. -/
theorem tothmeresz_problem62_false :
    ∃ (G : Graph 5 4) (rot : Dart 5 4 → Dart 5 4) (base : Dart 5 4),
      (incGraph G).Connected ∧ RibbonValid G rot base ∧
      ¬ ∃ F : HTree 4 → Equiv.Perm (Fin 4), ctCompatible G F ∧ realizesEmbedding G rot base F :=
  ⟨G,rot,base,connected_G,valid_ribbon,no_compatible_order⟩

#print axioms tothmeresz_problem62_false
end HypergraphActivities
