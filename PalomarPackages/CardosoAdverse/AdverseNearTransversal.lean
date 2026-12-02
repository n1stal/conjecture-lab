module
public import AdverseParity
@[expose] public section
namespace Cardoso
noncomputable section
open Finset
variable {q : ℕ} [NeZero q]
set_option linter.unusedSectionVars false

def nearCell (m r : ℕ) : Cell q := ((r:ZMod q),((if r<m then r else r+1:ℕ):ZMod q))

theorem nearCell_row (m r : ℕ) : (nearCell (q:=q) m r).1=(r:ZMod q) := rfl

theorem nearCell_col (m r : ℕ) : (nearCell (q:=q) m r).2=((if r<m then r else r+1:ℕ):ZMod q) := rfl

theorem nearCell_symbol (m r : ℕ) : (nearCell (q:=q) m r).1+(nearCell (q:=q) m r).2 =
    ((if r<m then 2*r else 2*r+1:ℕ):ZMod q) := by
  rw [nearCell_row,nearCell_col]
  split <;> simp <;> ring

theorem nearCell_injective {m r s : ℕ} (hq:q=2*m) (hr:r<q-1) (hs:s<q-1)
    (h:r≠s) : nearCell (q:=q) m r ≠ nearCell m s :=
  fun he => small_cast_ne (by omega) (by omega) h (congrArg Prod.fst he)

theorem nearCell_col_ne {m r s : ℕ} (hq:q=2*m) (hr:r<q-1) (hs:s<q-1)
    (h:r≠s) : (nearCell (q:=q) m r).2 ≠ (nearCell m s).2 := by
  rw [nearCell_col,nearCell_col]
  apply small_cast_ne (q:=q)
  · split <;> omega
  · split <;> omega
  · split <;> split <;> omega

theorem nearCell_sym_val {m r : ℕ} (hq:q=2*m) (hr:r<q-1) :
    (((nearCell (q:=q) m r).1+(nearCell m r).2):ZMod q).val =
      if r<m then 2*r else 2*(r-m)+1 := by
  rw [nearCell_symbol]
  split_ifs with h
  · rw [ZMod.val_natCast_of_lt (by omega)]
  · rw [ZMod.val_natCast]
    have hq' : 2*r+1 = (2*(r-m)+1)+q := by omega
    rw [hq',Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem nearCell_sym_ne {m r s : ℕ} (hq:q=2*m) (hr:r<q-1) (hs:s<q-1)
    (h:r≠s) : (nearCell (q:=q) m r).1+(nearCell m r).2 ≠
      (nearCell m s).1+(nearCell m s).2 := by
  intro H
  have H' := congrArg ZMod.val H
  rw [nearCell_sym_val hq hr,nearCell_sym_val hq hs] at H'
  split_ifs at H' <;> omega

theorem near_transversal (he:Even q) : ∃ S : Finset (Cell q),
    stableCard (latin q) S ∧ S.card=q-1 := by
  obtain ⟨m,hm⟩ := he
  have hq:q=2*m := by omega
  let S := (Finset.range (q-1)).image (nearCell (q:=q) m)
  have hinj : Set.InjOn (nearCell (q:=q) m) (↑(Finset.range (q-1)):Set ℕ) := by
    intro r hr s hs H
    apply Classical.byContradiction
    intro hne
    exact nearCell_injective hq (Finset.mem_range.mp hr) (Finset.mem_range.mp hs) hne H
  refine ⟨S,?_,?_⟩
  · intro u hu v hv ha
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hv
    have hr' := Finset.mem_range.mp hr
    have hs' := Finset.mem_range.mp hs
    have hn : r≠s := fun e => ha.1 (congrArg (nearCell m) e)
    rcases ha.2 with h|h|h
    · exact small_cast_ne (q:=q) (by omega) (by omega) hn h
    · exact nearCell_col_ne hq hr' hs' hn h
    · exact nearCell_sym_ne hq hr' hs' hn h
  · rw [Finset.card_image_of_injOn hinj,Finset.card_range]

end
end Cardoso
#print axioms Cardoso.near_transversal
