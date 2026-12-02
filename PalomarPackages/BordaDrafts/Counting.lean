module
public import Classification
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fintype.Perm

@[expose] public section
namespace Borda
open Equiv

def Bounded {n : Nat} (e : Perm (Fin n)) : Prop :=
  ∀ i, (e i).val ≤ i.val+1

abbrev FirstHalves (n : Nat) := {e : Perm (Fin n) // Bounded e}

instance {n : Nat} (e : Perm (Fin n)) : Decidable (Bounded e) :=
  inferInstanceAs (Decidable (∀ i, (e i).val ≤ i.val+1))

private theorem stepBound {n : Nat} (p : Fin (n+2)) (e : Perm (Fin (n+1))) :
    Bounded (Perm.decomposeFin.symm (p,e)) ↔ p.val < 2 ∧ Bounded e := by
  constructor
  · intro hb
    have hz := hb 0
    simp [Perm.decomposeFin_symm_apply_zero] at hz
    refine ⟨by omega,?_⟩
    intro i
    have hh := hb i.succ
    rw [Perm.decomposeFin_symm_apply_succ] at hh
    by_cases h : (e i).succ = p
    · have h1 := congrArg Fin.val h
      simp only [Fin.val_succ] at h1
      omega
    · simpa [swap_apply_def, Fin.succ_ne_zero, h, Fin.val_succ] using hh
  · rintro ⟨hp,he⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [Perm.decomposeFin_symm_apply_zero] using (show p.val ≤ 1 by omega)
    · rw [Perm.decomposeFin_symm_apply_succ]
      by_cases h : (e j).succ = p
      · simp [h]
      · simpa [swap_apply_def,Fin.succ_ne_zero,h,Fin.val_succ] using he j

private def smallChoice (n : Nat) : {p : Fin (n+2) // p.val < 2} ≃ Fin 2 where
  toFun p := ⟨p.val.val,p.property⟩
  invFun x := ⟨⟨x.val,by omega⟩,x.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def halve (n : Nat) :
    FirstHalves (n+2) ≃ Fin 2 × FirstHalves (n+1) := by
  let e : Perm (Fin (n+2)) ≃ Fin (n+2) × Perm (Fin (n+1)) := Perm.decomposeFin
  refine (e.subtypeEquiv (q := fun x => x.1.val < 2 ∧ Bounded x.2) ?_).trans
    (Equiv.subtypeProdEquivProd.trans ((smallChoice n).prodCongr (Equiv.refl _)))
  intro σ
  obtain ⟨⟨p,π⟩,rfl⟩ := e.symm.surjective σ
  simpa [e] using stepBound p π

theorem firstHalves_card (n : Nat) : Fintype.card (FirstHalves (n+1)) = 2^n := by
  induction n with
  | zero =>
    have : Fintype.card (FirstHalves 1) = 1 := by decide
    simpa using this
  | succ n ih =>
    rw [Fintype.card_congr (halve n),Fintype.card_prod,Fintype.card_fin,ih,pow_succ,Nat.mul_comm]

theorem labelledParameters_card (n : Nat) :
    Fintype.card (Perm (Fin (n+1)) × FirstHalves (n+1)) = (n+1).factorial * 2^n := by
  simp [Fintype.card_prod,Fintype.card_perm,firstHalves_card]

end Borda

