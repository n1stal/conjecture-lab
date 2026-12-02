module

public import Model
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ThieryHSOP
open scoped Sym2

theorem gap_pos (s : Slot k) : 0 < gap s := by
  rcases s with ⟨t,b,r,c⟩
  unfold gap
  have hr := r.isLt
  omega

theorem gap_le (s : Slot k) : gap s ≤ 6*k := by
  rcases s with ⟨t,b,r,c⟩
  unfold gap
  have hb := b.isLt
  have hc := c.isLt
  omega

theorem source_add_gap (s : Slot k) : source s + (gap s : Vert k) = target s := by
  rcases s with ⟨t,b,r,c⟩
  unfold source gap target
  have hr := r.isLt
  have heq : 3*r.val + (6*b.val+4+c.val-3*r.val) = 6*b.val+4+c.val := by omega
  rw [add_assoc, ← Nat.cast_add, heq]

theorem target_ne_source (s : Slot k) : target s ≠ source s := by
  intro h
  have he := source_add_gap s
  rw [h] at he
  have hz : (gap s : Vert k) = 0 := by
    exact add_left_cancel (he.trans (add_zero _).symm)
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt (by have := gap_le s; omega)] at hv
  simp at hv
  have := gap_pos s
  omega

def slotEdge (s : Slot k) : Edge (Vert k) :=
  ⟨s(source s, target s), fun h => target_ne_source s (Sym2.mk_isDiag_iff.mp h).symm⟩

theorem gap_inj_fields (s t : Slot k) (h : gap s = gap t) : s.2 = t.2 := by
  rcases s with ⟨x,b,r,c⟩
  rcases t with ⟨y,b',r',c'⟩
  change 6*b.val+4+c.val-3*r.val = 6*b'.val+4+c'.val-3*r'.val at h
  have hb := b.isLt
  have hb' := b'.isLt
  have hr := r.isLt
  have hr' := r'.isLt
  have hc := c.isLt
  have hc' := c'.isLt
  have hbb : b.val = b'.val := by omega
  have hrr : r.val = r'.val := by omega
  have hcc : c.val = c'.val := by omega
  simp [Fin.ext hbb, Fin.ext hrr, Fin.ext hcc]

theorem slotEdge_injective (k : ℕ) : Function.Injective (@slotEdge k) := by
  intro s t h
  have h' := Sym2.eq_iff.mp (congrArg Subtype.val h)
  rcases h' with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · have hg : (gap s : Vert k) = (gap t : Vert k) := by
      apply add_left_cancel (a:=source s)
      rw [source_add_gap, hs, source_add_gap, ht]
    have hv := congrArg ZMod.val hg
    rw [ZMod.val_natCast_of_lt (by have := gap_le s; omega),
      ZMod.val_natCast_of_lt (by have := gap_le t; omega)] at hv
    have he := gap_inj_fields s t hv
    apply Prod.ext _ he
    unfold source at hs
    rw [he] at hs
    exact add_right_cancel hs
  · have hsum : ((gap s + gap t : ℕ) : Vert k) = 0 := by
      have h1 := source_add_gap s
      have h2 := source_add_gap t
      rw [hs, ht] at h1
      rw [Nat.cast_add]
      have he : source t + ((gap t : Vert k) + (gap s : Vert k)) = source t := by
        rw [← add_assoc, h2, h1]
      have hh : (gap t : Vert k) + (gap s : Vert k) = 0 :=
        add_left_cancel (he.trans (add_zero _).symm)
      simpa [add_comm] using hh
    have hv := congrArg ZMod.val hsum
    rw [ZMod.val_natCast_of_lt (by have := gap_le s; have := gap_le t; omega)] at hv
    simp at hv
    have := gap_pos s
    omega

theorem exists_slot_of_forward (u v : Vert k)
    (hpos : 0 < (v-u).val) (hle : (v-u).val ≤ 6*k) :
    ∃ s : Slot k, source s = u ∧ target s = v := by
  let d := (v-u).val
  let b : Fin k := ⟨(d-1)/6, by dsimp [d]; omega⟩
  let r : Fin 2 := ⟨if (d-1)%6 < 3 then 1 else 0, by split <;> decide⟩
  let c : Fin 3 := ⟨(d-1)%3, Nat.mod_lt _ (by decide)⟩
  let s : Slot k := (u-(3*r.val : ℕ), b,r,c)
  have hs : source s = u := by simp [source,s]
  have hg : gap s = d := by
    simp only [gap,s,b,r,c]
    split <;> omega
  refine ⟨s,hs,?_⟩
  rw [← source_add_gap, hs, hg]
  dsimp [d]
  rw [ZMod.natCast_zmod_val]
  abel

theorem slotEdge_surjective (k : ℕ) : Function.Surjective (@slotEdge k) := by
  rintro ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hne : u ≠ v := fun h => he (Sym2.mk_isDiag_iff.mpr h)
    have hpos : 0 < (v-u).val := by
      have hz : v-u ≠ 0 := sub_ne_zero.mpr hne.symm
      exact Nat.pos_of_ne_zero (fun h => hz ((ZMod.val_eq_zero _).mp h))
    by_cases hle : (v-u).val ≤ 6*k
    · obtain ⟨s,hs,ht⟩ := exists_slot_of_forward u v hpos hle
      exact ⟨s,Subtype.ext (by simp [slotEdge,hs,ht])⟩
    · have hneg : u-v = -(v-u) := by ring
      have hnv : NeZero (v-u) := ⟨sub_ne_zero.mpr hne.symm⟩
      have hval : (u-v).val = 12*k+1-(v-u).val := by
        rw [hneg,ZMod.val_neg_of_ne_zero]
      have hlt := ZMod.val_lt (v-u)
      obtain ⟨s,hs,ht⟩ := exists_slot_of_forward v u (by omega) (by omega)
      exact ⟨s,Subtype.ext (by simp [slotEdge,hs,ht,Sym2.eq_swap])⟩

noncomputable def slotEquiv (k : ℕ) : Slot k ≃ Edge (Vert k) :=
  Equiv.ofBijective slotEdge ⟨slotEdge_injective k,slotEdge_surjective k⟩

@[simp] theorem slotEquiv_apply (s : Slot k) : slotEquiv k s=slotEdge s := rfl

end ThieryHSOP
