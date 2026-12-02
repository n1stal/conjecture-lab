module
public import ParityCard
@[expose] public section
namespace GenusTutteStep
open Finset Classical
noncomputable section

theorem fixedParity_full_card (h:ℕ) (p:Bool) :
    Fintype.card (FixedParity (univ:Finset (Fin h)) p)=
      if parityBit (fun _:Fin h=>true)=p then 1 else 0 := by
  let w0 : FixedWords (univ:Finset (Fin h)) := ⟨fun _=>true,by simp⟩
  have hu : ∀ w:FixedWords (univ:Finset (Fin h)),w=w0 := by
    intro w
    apply Subtype.ext
    funext i
    exact w.property i (mem_univ i)
  by_cases hp:parityBit (fun _:Fin h=>true)=p
  · rw [ite_eq_left hp]
    let w : FixedParity (univ:Finset (Fin h)) p := ⟨w0,hp⟩
    let _ : Unique (FixedParity (univ:Finset (Fin h)) p) :=
      ⟨⟨w⟩,fun x=>Subtype.ext (hu x.val)⟩
    simp
  · rw [ite_eq_right hp]
    let _ : IsEmpty (FixedParity (univ:Finset (Fin h)) p) := ⟨fun w=>by
      apply hp
      have hh := w.property
      rw [hu w.val] at hh
      exact hh⟩
    simp

theorem parityMeet_full_card (h L:ℕ) (aug p:Bool) :
    (parityMeet h L aug p univ).card =
      ((if aug then 1 else 0)+(if parityBit (fun _:Fin h=>true)=p then 1 else 0))*L := by
  rw [meet_card_raw, fixedParity_full_card]
  simp

theorem all_true_parity (h:ℕ) : parityBit (fun _:Fin h=>true)=decide (h%2=1) := by
  simp [parityBit]

def pureWordFiber {h L:ℕ} (p:Bool) (w:Fin h→Bool) : Finset (ParityGround h L false p) :=
  univ.filter (fun e=>parityWord e=w)

theorem pureWordFiber_card {h L:ℕ} (p:Bool) (w:Fin h→Bool) (hp:parityBit w=p) :
    (pureWordFiber (L:=L) p w).card=L := by
  let e : ↥(pureWordFiber (L:=L) p w) ≃ Fin L :=
    { toFun := fun x=>x.val.2
      invFun := fun l=>⟨(Sum.inr ⟨w,hp⟩,l),by
        apply Finset.mem_filter.mpr
        exact ⟨mem_univ _,rfl⟩⟩
      left_inv := by
        rintro ⟨⟨a,l⟩,ha⟩
        rcases a with ⟨c,v⟩|⟨v,hv⟩
        · exact Fin.elim0 c
        · have h : v=w := ((Finset.mem_filter.mp ha).2)
          subst v
          rfl
      right_inv := fun _=>rfl }
  rw [←Fintype.card_coe,Fintype.card_congr e]
  simp

def petalWord (i:Fin 3) : Fin 3→Bool := fun j=>decide (j=i)
def oddPetal (L:ℕ) (i:Fin 3) : Finset (ParityGround 3 L false true) :=
  pureWordFiber true (petalWord i)
def oddA (L:ℕ) (i:Fin 3) : Finset (ParityGround 3 L false true) := (oddPetal L i)ᶜ

theorem petal_parity (i:Fin 3) : parityBit (petalWord i)=true := by
  fin_cases i <;> decide

theorem oddPetal_card (L:ℕ) (i:Fin 3) : (oddPetal L i).card=L :=
  pureWordFiber_card true (petalWord i) (petal_parity i)

theorem oddA_card (L:ℕ) (i:Fin 3) : (oddA L i).card=3*L := by
  rw [oddA,card_compl,oddPetal_card,parityGround_card (by decide) false true]
  simp
  omega

theorem oddPetal_disjoint (L:ℕ) (i j:Fin 3) (hij:i≠j) :
    Disjoint (oddPetal L i) (oddPetal L j) := by
  apply Finset.disjoint_left.mpr
  intro e hi hj
  have hi' : parityWord e=petalWord i := by simpa [oddPetal,pureWordFiber] using hi
  have hj' : parityWord e=petalWord j := by simpa [oddPetal,pureWordFiber] using hj
  have he := congrFun (hi'.symm.trans hj') i
  simp [petalWord,hij] at he

theorem oddA_union (L:ℕ) (i j:Fin 3) (hij:i≠j) : oddA L i∪oddA L j=univ := by
  ext e
  have hd : e∈oddPetal L i → e∉oddPetal L j := by
    intro he hj
    exact Finset.disjoint_left.mp (oddPetal_disjoint L i j hij) he hj
  simp only [oddA,mem_union,mem_compl,mem_univ,iff_true]
  by_cases h:e∈oddPetal L i
  · exact Or.inr (hd h)
  · exact Or.inl h

theorem oddWord_lemma :
    ∀ (w:Fin 3→Bool) (i j k:Fin 3), parityBit w=true → i≠j → i≠k → j≠k →
      (w≠petalWord i ∧ w≠petalWord j ↔ w k=true) := by
  decide

theorem oddA_inter (L:ℕ) (i j k:Fin 3) (hij:i≠j) (hik:i≠k) (hjk:j≠k) :
    oddA L i∩oddA L j=parityH 3 L false true k := by
  ext e
  simp only [mem_inter,oddA,mem_compl,oddPetal,pureWordFiber,mem_filter,mem_univ,true_and,
    mem_parityH]
  exact oddWord_lemma (parityWord e) i j k (pure_parity e) hij hik hjk

end
end GenusTutteStep
