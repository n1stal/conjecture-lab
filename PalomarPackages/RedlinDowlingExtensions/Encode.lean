module
public import Closure
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Powerset
@[expose] public section
namespace DowlingExtensions
open Finset
abbrev PairSupport {n : ℕ} (p : Fin n) := {s : Finset (Fin n) // p∈s}
abbrev PairVec {n : ℕ} {p : Fin n} (s : PairSupport p) :=
  {v : Vec n // supp v=s.val ∨ supp v=s.valᶜ}
abbrev FullVec (n : ℕ) := {v : Vec n // supp v=univ}
def pairOf {n : ℕ} (p : Fin n) (x : Vec n) : PairSupport p :=
  if h:p∈supp x then ⟨supp x,h⟩ else ⟨(supp x)ᶜ,by simpa using h⟩
theorem pairOf_support {n : ℕ} (p : Fin n) (x : Vec n) :
    supp x = (pairOf p x).val ∨ supp x=(pairOf p x).valᶜ := by
  unfold pairOf
  split <;> simp
noncomputable def atomCode {n : ℕ} {p : Fin n} (B : Set (Vec n))
    (s : PairSupport p) : Option (PairVec s) := by
  classical
  exact if h : ∃ x:PairVec s,FreeAtom B x.val then some (Classical.choose h) else none
theorem atomCode_prop {n : ℕ} {p : Fin n} {B : Set (Vec n)} {s : PairSupport p}
    {x : PairVec s} (h : atomCode B s=some x) : FreeAtom B x.val := by
  unfold atomCode at h
  split at h
  · obtain rfl := Option.some.inj h.symm
    exact Classical.choose_spec ‹_›
  · simp at h
theorem atomCode_present {n : ℕ} {p : Fin n} {B : Set (Vec n)} {s : PairSupport p}
    {x : PairVec s} (h : FreeAtom B x.val) :
    ∃ y : PairVec s, atomCode B s=some y := by
  unfold atomCode
  split
  · exact ⟨_,rfl⟩
  · exact False.elim (‹¬∃ x:PairVec s,FreeAtom B x.val› ⟨x,h⟩)
theorem supports_match {n : ℕ} {p : Fin n} {s : PairSupport p} (x y : PairVec s) :
    supp x.val=supp y.val ∨ supp x.val=(supp y.val)ᶜ := by
  rcases x.property with h|h <;> rcases y.property with k|k
  · exact Or.inl (h.trans k.symm)
  · right; rw [h,k,compl_compl]
  · right; rw [h,k]
  · exact Or.inl (h.trans k.symm)
def fullCode {n : ℕ} (B : Set (Vec n)) : Set (FullVec n) := {x | x.val∈B}
theorem fullCode_eq_full {n : ℕ} {B C : Set (Vec n)} (h : fullCode B=fullCode C) :
    Full B=Full C := by
  ext x
  constructor <;> intro hx
  · exact ⟨show (⟨x,hx.2⟩:FullVec n)∈fullCode C from h ▸ hx.1,hx.2⟩
  · exact ⟨show (⟨x,hx.2⟩:FullVec n)∈fullCode B from h.symm ▸ hx.1,hx.2⟩
theorem derived_eq_of_full {n : ℕ} {B C : Set (Vec n)} (h : Full B=Full C) :
    Derived B=Derived C := by unfold Derived; rw [h]
theorem decode_subset {n : ℕ} (p : Fin n) {B C : Set (Vec n)}
    (hB : Closed B) (hC : Closed C) (hF : fullCode B=fullCode C)
    (hA : ∀ s:PairSupport p,atomCode B s=atomCode C s) : B⊆C := by
  have hD := derived_eq_of_full (fullCode_eq_full hF)
  suffices hh : ∀ m (x : Vec n), (supp x).card=m → x∈B → x∈C by
    intro x hx
    exact hh _ x rfl hx
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x hx hxB
    by_cases hd : x∈Derived B
    · exact derived_subset hC (hD ▸ hd)
    by_cases ha : Atom B x
    · let s := pairOf p x
      let xx : PairVec s := ⟨x,pairOf_support p x⟩
      obtain ⟨yy,hy⟩ := atomCode_present (B:=B) (s:=s) (x:=xx) ⟨ha,hd⟩
      have hyB := atomCode_prop hy
      have hyC := atomCode_prop ((hA s).symm ▸ hy)
      rcases freeAtom_unique hB (x:=x) (y:=yy.val) ⟨ha,hd⟩ hyB (supports_match xx yy) with h|h
      · rw [h]; exact hyC.1.1
      · rw [h]; exact hC.2.1 _ hyC.1.1
    · have he : ∃ a∈B, ∃ b∈B, Disjoint (supp a) (supp b) ∧ x=a+b := by
        by_contra hh; exact ha ⟨hxB,hh⟩
      obtain ⟨a,ham,b,hb,hab,rfl⟩ := he
      have hapos : 0<(supp a).card := by
        by_contra hh
        have hz : supp a=∅ := card_eq_zero.mp (by omega)
        exact hB.1 ((supp_empty_iff a).mp hz ▸ ham)
      have hbpos : 0<(supp b).card := by
        by_contra hh
        have hz : supp b=∅ := card_eq_zero.mp (by omega)
        exact hB.1 ((supp_empty_iff b).mp hz ▸ hb)
      rw [supp_add_disjoint _ _ hab,card_union_of_disjoint hab] at hx
      exact hC.2.2.1 a (ih _ (by omega) a rfl ham) b (ih _ (by omega) b rfl hb) hab
noncomputable def encode {n : ℕ} (p : Fin n) (B : {B:Set (Vec n)//Closed B}) :
    Set (FullVec n) × ((s:PairSupport p) → Option (PairVec s)) :=
  (fullCode B.val,atomCode B.val)
theorem encode_injective {n : ℕ} (p : Fin n) : Function.Injective (encode p) := by
  intro B C h
  have hF : fullCode B.val=fullCode C.val := congrArg Prod.fst h
  have hA : ∀s,atomCode B.val s=atomCode C.val s := congrFun (congrArg Prod.snd h)
  apply Subtype.ext
  exact Set.Subset.antisymm (decode_subset p B.property C.property hF hA)
    (decode_subset p C.property B.property hF.symm (fun s=>(hA s).symm))
end DowlingExtensions
