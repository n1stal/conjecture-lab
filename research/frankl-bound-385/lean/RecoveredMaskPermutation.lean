import RecoveredRankBernstein
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Finset.Powerset


noncomputable section
open scoped BigOperators
open Equiv Finset Nat
namespace FranklRecovery.Rank

variable {α : Type*} [Fintype α] [DecidableEq α]
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable
/-- Event that a permutation's image on predicate p is exactly q. -/
abbrev ImageCuts (p q : α→Prop) := {e : Equiv.Perm α // ∀ x, p x ↔ q (e x)}

theorem splice_yes {p q:α→Prop} [DecidablePred p] [DecidablePred q]
    (e : Subtype p ≃ Subtype q) (f : {x//¬p x} ≃ {x//¬q x}) {x:α} (hx:p x) :
    Equiv.subtypeCongr e f x = (e ⟨x,hx⟩:α) := by
  simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos hx]
theorem splice_no {p q:α→Prop} [DecidablePred p] [DecidablePred q]
    (e : Subtype p ≃ Subtype q) (f : {x//¬p x} ≃ {x//¬q x}) {x:α} (hx:¬p x) :
    Equiv.subtypeCongr e f x = (f ⟨x,hx⟩:α) := by
  simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg hx]

def splitCut (p q:α→Prop) [DecidablePred p] [DecidablePred q] :
    ImageCuts p q ≃ (Subtype p ≃ Subtype q) × ({x//¬p x} ≃ {x//¬q x}) where
  toFun z := (z.1.subtypeEquiv z.2, z.1.subtypeEquiv (fun x=>not_congr (z.2 x)))
  invFun z := ⟨Equiv.subtypeCongr z.1 z.2, fun x => by
    by_cases h:p x
    · rw [splice_yes z.1 z.2 h]
      exact iff_of_true h (z.1 ⟨x,h⟩).2
    · rw [splice_no z.1 z.2 h]
      exact iff_of_false h (z.2 ⟨x,h⟩).2⟩
  left_inv z := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases hx:p x
    · exact splice_yes _ _ hx
    · exact splice_no _ _ hx
  right_inv z := by
    apply Prod.ext
    · apply Equiv.ext
      intro x
      apply Subtype.ext
      exact splice_yes _ _ x.2
    · apply Equiv.ext
      intro x
      apply Subtype.ext
      exact splice_no _ _ x.2

theorem card_cut (p q:α→Prop) [DecidablePred p] [DecidablePred q]
    (e:Subtype p ≃ Subtype q) (f:{x//¬p x} ≃ {x//¬q x}) :
    Fintype.card (ImageCuts p q) = (Fintype.card (Subtype p)).factorial *
       (Fintype.card {x//¬p x}).factorial := by
  rw [Fintype.card_congr (splitCut p q), Fintype.card_prod,
    Fintype.card_equiv e, Fintype.card_equiv f]
def belowEquiv (n k:ℕ) (hk:k≤n) : {i:Fin n // i.val<k} ≃ Fin k where
  toFun i := ⟨i.1.val,i.2⟩
  invFun i := ⟨⟨i.val,lt_of_lt_of_le i.isLt hk⟩,i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

def maskAt (n k:ℕ) (e:Equiv.Perm (Fin n)) (i:Fin n) : Bool :=
  if (e.symm i).val<k then false else true
def heldCount {n:ℕ} (d:Fin n→Bool) := Fintype.card {i // d i=false}

theorem maskAt_iff (n k:ℕ) (e:Equiv.Perm (Fin n)) (d: Fin n→Bool) :
    maskAt n k e = d ↔ ∀ i, i.val<k ↔ d (e i)=false := by
  constructor
  · intro h i
    simp [←h,maskAt]
  · intro h
    funext i
    have z:=h (e.symm i)
    simp only [Equiv.apply_symm_apply] at z
    by_cases a:(e.symm i).val<k
    · simp [maskAt,a,z.mp a]
    · have b: d i ≠ false := (not_congr z).mp a
      simp [maskAt,a,Bool.eq_true_of_not_eq_false b]

theorem card_irrel' (T : Type*) (f g : Fintype T) : @Fintype.card T f = @Fintype.card T g := by
  rw [Subsingleton.elim f g]

theorem card_maskAt (n k:ℕ) (hk:k≤n) (d:Fin n→Bool) :
  Fintype.card {e:Equiv.Perm (Fin n) // maskAt n k e=d} =
    if heldCount d=k then k.factorial*(n-k).factorial else 0 := by
  let p := fun i:Fin n => i.val<k
  let q := fun i:Fin n => d i=false
  have hp:Fintype.card (Subtype p)=k := (Fintype.card_congr (belowEquiv n k hk)).trans (Fintype.card_fin _)
  have hq:Fintype.card (Subtype q)=heldCount d := rfl
  have E := Equiv.subtypeEquivRight (fun e : Equiv.Perm (Fin n) => maskAt_iff n k e d)
  rw [Fintype.card_congr E]
  by_cases c:heldCount d=k
  · rw [ite_eq_left c]
    have A:Fintype.card (Subtype p)=Fintype.card (Subtype q):=hp.trans (hq.trans c).symm
    have B:=Fintype.card_compl_eq_card_compl p q A
    have H:=card_cut p q (Fintype.equivOfCardEq A) (Fintype.equivOfCardEq B)
    rw [Fintype.card_subtype_compl, hp, Fintype.card_fin] at H
    exact (card_irrel' _ _ _).trans H
  · rw [ite_eq_right c]
    apply Fintype.card_eq_zero_iff.mpr
    constructor
    intro z
    have eq:=Fintype.card_congr (z.1.subtypeEquiv (p:=p) (q:=q) z.2)
    exact c (hq.symm.trans (eq.symm.trans hp))

/-- Binomial count plus uniformly random complete permutation gives an actual
independent Bernoulli mask: this is equality of the probability at every atom. -/
theorem independent_mask_probability (n:ℕ) (t:ℝ) (d:Fin n→Bool) :
    (∑ k ∈ range (n+1), mass n k t *
      (Fintype.card {e:Equiv.Perm (Fin n) // maskAt n k e=d}:ℝ) / n.factorial)
      = t^(heldCount d)*(1-t)^(n-heldCount d) := by
  have hn:heldCount d≤n := by
    simpa [heldCount] using (Fintype.card_subtype_le (fun i:Fin n => d i=false))
  rw [Finset.sum_eq_single (heldCount d)]
  · rw [card_maskAt _ _ hn, ite_eq_left rfl,mass_eq]
    have H : (n.choose (heldCount d):ℝ)*(heldCount d).factorial*(n-heldCount d).factorial=n.factorial :=
      by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hn
    have hpos:(0:ℝ)<n.factorial:=by exact_mod_cast Nat.factorial_pos n
    rw [div_eq_iff hpos.ne']
    push_cast
    linear_combination t^(heldCount d)*(1-t)^(n-heldCount d)*H
  · intro b hb hne
    rw [card_maskAt n b (by have:=mem_range.mp hb;omega), ite_eq_right (Ne.symm hne)]
    simp
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

#print axioms independent_mask_probability
#print axioms card_cut
end FranklRecovery.Rank
