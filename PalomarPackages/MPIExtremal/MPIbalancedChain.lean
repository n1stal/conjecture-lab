module
public import MPIasymptoticLower
public import Mathlib.Algebra.BigOperators.Intervals
@[expose] public section
open Finset
namespace MPI

/-- Disjoint chains of residues modulo k on the standard n-element ground set. -/
@[instance_reducible] def chainOrder (n k:ℕ) : PartialOrder (Fin n) where
  le a b := a.val%k=b.val%k ∧ a.val≤b.val
  lt a b := (a.val%k=b.val%k ∧ a.val≤b.val) ∧ ¬(b.val%k=a.val%k ∧ b.val≤a.val)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl _:=⟨rfl,le_rfl⟩
  le_trans _ _ _ hab hbc:=⟨hab.1.trans hbc.1,hab.2.trans hbc.2⟩
  le_antisymm _ _ hab hba:=Fin.ext (le_antisymm hab.2 hba.2)

noncomputable def countFor (n:ℕ) (P:PartialOrder (Fin n)):ℕ :=
  @extensionCount (Fin n) P inferInstance
    (Classical.decRel (fun a b:Fin n=>@LE.le (Fin n) P.toLE a b)) univ

noncomputable def compFor (n:ℕ) (P:PartialOrder (Fin n)):ℕ :=
  @comparableCount (Fin n) P inferInstance
    (Classical.decRel (fun a b:Fin n=>@LE.le (Fin n) P.toLE a b)) univ

noncomputable def chainPreds (n k:ℕ) (v:Fin n):Finset (Fin n):=
  @preds (Fin n) (chainOrder n k) inferInstance
    (Classical.decRel (fun a b:Fin n=>@LE.le (Fin n) (chainOrder n k).toLE a b)) univ v

lemma mem_chainPreds (n k:ℕ) (v u:Fin n) :
    u∈chainPreds n k v↔(u.val%k=v.val%k ∧ u.val≤v.val) ∧ u≠v := by
  unfold chainPreds preds
  simp only [mem_filter,mem_univ,true_and]
  rfl

lemma chain_pred_card_le (n k:ℕ) (_hk:0<k) (v:Fin n) :
    (chainPreds n k v).card≤v.val/k := by
  have h:=Finset.card_le_card_of_injOn (fun u:Fin n=>u.val/k)
    (s:=chainPreds n k v) (t:=range (v.val/k)) (by
      intro u hu
      have hh:=(mem_chainPreds n k v u).mp hu
      have hlt:u.val<v.val:=lt_of_le_of_ne hh.1.2 (fun h=>hh.2 (Fin.ext h))
      have huD:=Nat.mod_add_div u.val k
      have hvD:=Nat.mod_add_div v.val k
      have hdiv:u.val/k<v.val/k:=by
        by_contra! h
        have hhD:=Nat.mul_le_mul_left k h
        omega
      exact mem_range.mpr hdiv)
    (by
      intro u hu w hw he
      have hh:=(mem_chainPreds n k v u).mp hu
      have hh':=(mem_chainPreds n k v w).mp hw
      apply Fin.ext
      have huD:=Nat.mod_add_div u.val k
      have hwD:=Nat.mod_add_div w.val k
      change u.val/k=w.val/k at he
      rw [he,hh.1.1] at huD
      omega)
  simpa using h

lemma chain_density (n k:ℕ) (hk:0<k) :
    k*(2*compFor n (chainOrder n k))≤n*(n-1) := by
  have hlocal:∀v:Fin n,k*(chainPreds n k v).card≤v.val:=by
    intro v
    have h:=chain_pred_card_le n k hk v
    exact (Nat.mul_le_mul_left k h).trans (Nat.mul_div_le _ _)
  have hh : k*compFor n (chainOrder n k)≤∑ v:Fin n,v.val := by
    change k*(∑ v:Fin n,(chainPreds n k v).card)≤_
    rw [mul_sum]
    exact sum_le_sum (fun v _=>hlocal v)
  have hsum:2*(∑ v:Fin n,v.val)=n*(n-1):=by
    rw [Fin.sum_univ_eq_sum_range (fun x:ℕ=>x)]
    rw [Nat.mul_comm]
    exact Finset.sum_range_id_mul_two n
  nlinarith
end MPI
