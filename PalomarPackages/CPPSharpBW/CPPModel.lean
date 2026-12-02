module
public import Mathlib.Order.Extension.Linear
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
@[expose] public section
namespace CPP
open Finset
universe u
section
variable {V : Type u} [hF:Fintype V] [hP:PartialOrder V]

noncomputable def maps (t:ℕ) : Finset (V→Fin t) := by
  classical exact univ.filter Monotone

noncomputable def omega (t:ℕ) : ℕ := (maps (V:=V) t).card

lemma mem_maps {t:ℕ} {f:V→Fin t} : f∈maps t ↔ Monotone f := by
  classical simp [maps]

lemma omega_pos {t:ℕ} (ht:0<t) : 0<omega (V:=V) t := by
  classical
  exact card_pos.mpr ⟨fun _=>⟨0,ht⟩, mem_maps.mpr (fun _ _ _=>le_rfl)⟩

noncomputable def ext (n:ℕ) : Finset (Fin n ≃ V) := by
  classical exact univ.filter (fun e=>∀ i j, i<j → ¬ e j ≤ e i)

lemma mem_ext {n:ℕ} {e:Fin n ≃ V} : e∈ext n ↔ ∀ i j, i<j → ¬e j≤e i := by
  classical simp [ext]

lemma ext_mono {n:ℕ} {e:Fin n ≃ V} (he:e∈ext n) {i j:Fin n} (h:e i≤e j) : i≤j := by
  by_contra! hh
  exact mem_ext.mp he _ _ hh h

lemma natural_label (n:ℕ) (hn:Fintype.card V=n) :
    ∃ lab:V→ℕ, Function.Injective lab ∧ Monotone lab := by
  classical
  let e : V ≃ LinearExtension V := Equiv.refl V
  let : Fintype (LinearExtension V) := Fintype.ofEquiv V e
  let o := Fintype.orderIsoFinOfCardEq (LinearExtension V) ((Fintype.card_congr e).symm.trans hn)
  let lab : V→ℕ := fun v=>(o.symm (toLinearExtension v)).val
  refine ⟨lab,?_,?_⟩
  · intro x y h
    have hh : o.symm (toLinearExtension x)=o.symm (toLinearExtension y):=Fin.ext h
    have hh' := o.symm.injective hh
    exact hh'
  · intro x y h
    exact o.symm.monotone (toLinearExtension.monotone h)

noncomputable def desc (lab:V→ℕ) {p:ℕ} (e:Fin (p+1)≃V) (i:Fin p):ℕ :=
  if lab (e i.succ) < lab (e i.castSucc) then 1 else 0

noncomputable def des (lab:V→ℕ) {p:ℕ} (e:Fin (p+1)≃V):ℕ :=
  ∑ i:Fin p, desc lab e i

end
end CPP
