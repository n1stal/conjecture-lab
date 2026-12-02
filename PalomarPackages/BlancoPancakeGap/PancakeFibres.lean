module

public import PancakeInsert

@[expose] public section

-- These six options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Pancake
noncomputable section
variable {n : ℕ}

def pairFiber (x y : Fin (n+1)) (a b : ZMod 2) (g : Deck 2 (n+1)) : Prop :=
  ((g.pos y).val=(g.pos x).val+1 ∧ g.color x=a ∧ g.color y=b) ∨
  ((g.pos x).val=(g.pos y).val+1 ∧ g.color x=a+1 ∧ g.color y=b+1)

def tailFiber (y : Fin (n+1)) (b : ZMod 2) (g : Deck 2 (n+1)) : Prop :=
  g.pos y=Fin.last n ∧ g.color y=b

theorem color_cases (a c : ZMod 2) : c=a ∨ c=a+1 := by
  have h : ∀ a c : ZMod 2, c=a ∨ c=a+1 := by decide
  exact h a c

theorem color_ne_next (a : ZMod 2) : a+1 ≠ a := by
  have h : ∀ a : ZMod 2, a+1≠a := by decide
  exact h a

def expandPair (x y : Fin (n+1)) (hxy : x≠y) (a b : ZMod 2)
    (h : Deck 2 n) : Deck 2 (n+1) :=
  let i := unskip y x hxy
  let q := h.pos i
  if h.color i=a then
    insertDeck h y ⟨q.val+1,by have := q.isLt; omega⟩ b
  else insertDeck h y ⟨q.val,by have := q.isLt; omega⟩ (b+1)

theorem expandPair_mem (x y : Fin (n+1)) (hxy : x≠y) (a b : ZMod 2) (h : Deck 2 n) :
    pairFiber x y a b (expandPair x y hxy a b h) := by
  let i := unskip y x hxy
  let q := h.pos i
  have hx : skip y i=x := skip_unskip y x hxy
  unfold expandPair
  change pairFiber x y a b
      (if h.color i=a then insertDeck h y ⟨q.val+1,by have := q.isLt; omega⟩ b
       else insertDeck h y ⟨q.val,by have := q.isLt; omega⟩ (b+1))
  by_cases hc : h.color i=a
  · rw [ite_eq_left hc]
    left
    have hp := insertDeck_pos_skip h y ⟨q.val+1,by have := q.isLt; omega⟩ b i
    have hh := insertDeck_color_skip h y ⟨q.val+1,by have := q.isLt; omega⟩ b i
    rw [hx] at hp hh
    rw [insertDeck_pos_center, insertDeck_color_center,hp,hh]
    refine ⟨?_,hc,rfl⟩
    rw [skip_val]
    simp [q]
  · rw [ite_eq_right hc]
    right
    have hp := insertDeck_pos_skip h y ⟨q.val,by have := q.isLt; omega⟩ (b+1) i
    have hh := insertDeck_color_skip h y ⟨q.val,by have := q.isLt; omega⟩ (b+1) i
    rw [hx] at hp hh
    rw [insertDeck_pos_center,insertDeck_color_center,hp,hh]
    refine ⟨?_, (color_cases a (h.color i)).resolve_left hc, rfl⟩
    rw [skip_val]
    simp [q]

theorem delete_expandPair (x y : Fin (n+1)) (hxy : x≠y) (a b : ZMod 2)
    (h : Deck 2 n) :
    deleteDeck (expandPair x y hxy a b h) y=h := by
  unfold expandPair
  dsimp
  split <;> simp

theorem expand_deletePair (x y : Fin (n+1)) (hxy : x≠y) (a b : ZMod 2)
    (g : Deck 2 (n+1)) (hg : pairFiber x y a b g) :
    expandPair x y hxy a b (deleteDeck g y)=g := by
  let i := unskip y x hxy
  let h := deleteDeck g y
  let q := h.pos i
  have hx : skip y i=x := skip_unskip y x hxy
  have hcolor : h.color i=g.color x := by change g.color (skip y i)=_; rw [hx]
  have hpos : skip (g.pos y) q=g.pos x := by
    change skip (g.pos y) (deletePos g.pos y i)=_
    rw [deletePos_apply,hx]
  unfold expandPair
  change (if h.color i=a then insertDeck h y ⟨q.val+1,by have := q.isLt; omega⟩ b
    else insertDeck h y ⟨q.val,by have := q.isLt; omega⟩ (b+1))=g
  rcases hg with ⟨hab,hax,hby⟩ | ⟨hba,hax,hby⟩
  · rw [ite_eq_left (hcolor.trans hax)]
    have hd : (⟨q.val+1,by have := q.isLt; omega⟩ : Fin (n+1))=g.pos y := by
      apply Fin.ext
      have hpv := congrArg Fin.val hpos
      rw [skip_val] at hpv
      change q.val+1=(g.pos y).val
      split_ifs at hpv <;> omega
    rw [hd,← hby]
    exact insert_deleteDeck g y
  · rw [ite_eq_right (by rw [hcolor,hax]; exact color_ne_next a)]
    have hd : (⟨q.val,by have := q.isLt; omega⟩ : Fin (n+1))=g.pos y := by
      apply Fin.ext
      have hpv := congrArg Fin.val hpos
      rw [skip_val] at hpv
      change q.val=(g.pos y).val
      split_ifs at hpv <;> omega
    rw [hd,← hby]
    exact insert_deleteDeck g y

/-- The fixed oriented signed internal-bond fibre is in bijection with the
entire burnt deck space after compressing the pair into the surviving label x. -/
def pairFiberEquiv (x y : Fin (n+1)) (hxy : x≠y) (a b : ZMod 2) :
    {g : Deck 2 (n+1) // pairFiber x y a b g} ≃ Deck 2 n where
  toFun g := deleteDeck g.1 y
  invFun g := ⟨expandPair x y hxy a b g,expandPair_mem x y hxy a b g⟩
  left_inv g := Subtype.ext (expand_deletePair x y hxy a b g.1 g.2)
  right_inv g := delete_expandPair x y hxy a b g

def tailFiberEquiv (y : Fin (n+1)) (b : ZMod 2) :
    {g : Deck 2 (n+1) // tailFiber y b g} ≃ Deck 2 n where
  toFun g := deleteDeck g.1 y
  invFun g := ⟨insertDeck g y (Fin.last n) b, by simp [tailFiber]⟩
  left_inv g := by
    rcases g with ⟨g,hg⟩
    apply Subtype.ext
    change insertDeck (deleteDeck g y) y (Fin.last n) b=g
    rw [← hg.1, ← hg.2]
    exact insert_deleteDeck g y
  right_inv g := delete_insertDeck _ _ _ _


open Finset

def pairBond (x y : Fin (n+1)) (a b : ZMod 2) : Bond (n+1) :=
  {some (x,a+1),some (y,b)}

def tailBond (y : Fin (n+1)) (b : ZMod 2) : Bond (n+1) :=
  {some (y,b+1),none}

theorem pair_eq_cases {A : Type*} [DecidableEq A] {u v x y : A} (hxy:x≠y)
    (h : ({u,v}:Finset A)={x,y}) : (u=x ∧ v=y) ∨ (u=y ∧ v=x) := by
  have hu : u∈({x,y}:Finset A) := by rw [←h]; simp
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with hu|hu
  · left
    refine ⟨hu,?_⟩
    have hy : y∈({u,v}:Finset A) := by rw [h]; simp
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with he|he
    · exact (hxy (hu.symm.trans he.symm)).elim
    · exact he.symm
  · right
    refine ⟨hu,?_⟩
    have hx : x∈({u,v}:Finset A) := by rw [h]; simp
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with he|he
    · exact (hxy (he.trans hu)).elim
    · exact he.symm

theorem bondAt_pair_forward (g : Deck 2 (n+1)) (p x y : Fin (n+1)) (hxy:x≠y)
    (a b : ZMod 2) (h : bondAt g p=pairBond x y a b) :
    (pairFiber x y a b g) ∧ p.val=min (g.pos x).val (g.pos y).val := by
  have h11 : (1:ZMod 2)+1=0 := by decide
  unfold bondAt pairBond at h
  split_ifs at h with hp
  · let q : Fin (n+1) := ⟨p.val+1,hp⟩
    have hn : (some (x,a+1) : Port (n+1)) ≠ some (y,b) := by
      intro he
      exact hxy (congrArg Prod.fst (Option.some.inj he))
    rcases pair_eq_cases hn h with ⟨hr,hl⟩ | ⟨hr,hl⟩
    · unfold rightPort at hr
      unfold leftPort at hl
      have hr1 := congrArg Prod.fst (Option.some.inj hr)
      have hr2 := congrArg Prod.snd (Option.some.inj hr)
      have hl1 := congrArg Prod.fst (Option.some.inj hl)
      have hl2 := congrArg Prod.snd (Option.some.inj hl)
      change labelAt g p=x at hr1
      change labelAt g q=y at hl1
      have hpx : g.pos x=p := by rw [←hr1,pos_labelAt]
      have hpy : g.pos y=q := by rw [←hl1,pos_labelAt]
      have hc1 : g.color x=a := by
        change g.color (labelAt g p)+1=a+1 at hr2
        rw [hr1] at hr2
        exact add_right_cancel hr2
      have hc2 : g.color y=b := by
        change g.color (labelAt g q)=b at hl2
        rwa [hl1] at hl2
      refine ⟨Or.inl ⟨?_,hc1,hc2⟩,?_⟩
      · rw [hpx,hpy]
      · rw [hpx,hpy]
        change p.val=min p.val (p.val+1)
        omega
    · unfold rightPort at hr
      unfold leftPort at hl
      have hr1 := congrArg Prod.fst (Option.some.inj hr)
      have hr2 := congrArg Prod.snd (Option.some.inj hr)
      have hl1 := congrArg Prod.fst (Option.some.inj hl)
      have hl2 := congrArg Prod.snd (Option.some.inj hl)
      change labelAt g p=y at hr1
      change labelAt g q=x at hl1
      have hpy : g.pos y=p := by rw [←hr1,pos_labelAt]
      have hpx : g.pos x=q := by rw [←hl1,pos_labelAt]
      have hc2 : g.color y=b+1 := by
        change g.color (labelAt g p)+1=b at hr2
        rw [hr1] at hr2
        have hh := congrArg (fun z:ZMod 2 => z+1) hr2
        simpa [add_assoc,h11] using hh
      have hc1 : g.color x=a+1 := by
        change g.color (labelAt g q)=a+1 at hl2
        rwa [hl1] at hl2
      refine ⟨Or.inr ⟨?_,hc1,hc2⟩,?_⟩
      · rw [hpx,hpy]
      · rw [hpx,hpy]
        change p.val=min (p.val+1) p.val
        omega
  · have hnone : (none:Port (n+1)) ∈ ({some (x,a+1),some (y,b)}:Finset _) := by
      rw [←h]; simp
    simp at hnone

theorem pairFiber_bondAt (g : Deck 2 (n+1)) (x y : Fin (n+1)) (a b : ZMod 2)
    (hg : pairFiber x y a b g) : ∃ p, bondAt g p=pairBond x y a b := by
  have h11 : (1:ZMod 2)+1=0 := by decide
  rcases hg with ⟨hab,hax,hby⟩|⟨hba,hax,hby⟩
  · refine ⟨g.pos x,?_⟩
    have hp : (g.pos x).val+1<n+1 := by have := (g.pos y).isLt; omega
    have hy : (⟨(g.pos x).val+1,hp⟩ : Fin (n+1))=g.pos y := Fin.ext hab.symm
    rw [bondAt,dite_eq_left hp,hy,labelAt_pos,labelAt_pos]
    simp [rightPort,leftPort,pairBond,hax,hby]
  · refine ⟨g.pos y,?_⟩
    have hp : (g.pos y).val+1<n+1 := by have := (g.pos x).isLt; omega
    have hx : (⟨(g.pos y).val+1,hp⟩ : Fin (n+1))=g.pos x := Fin.ext hba.symm
    rw [bondAt,dite_eq_left hp,hx,labelAt_pos,labelAt_pos]
    simp [rightPort,leftPort,pairBond,hax,hby,add_assoc,h11,Finset.pair_comm]

theorem pairBond_mem_iff (g : Deck 2 (n+1)) (x y : Fin (n+1)) (hxy:x≠y)
    (a b : ZMod 2) : pairBond x y a b ∈ bondSet g ↔ pairFiber x y a b g := by
  unfold bondSet
  simp only [mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨p,h⟩
    exact (bondAt_pair_forward g p x y hxy a b h).1
  · exact pairFiber_bondAt g x y a b


theorem bondAt_tail_forward (g : Deck 2 (n+1)) (p y : Fin (n+1))
    (b : ZMod 2) (h : bondAt g p=tailBond y b) :
    tailFiber y b g ∧ p=Fin.last n := by
  unfold bondAt tailBond at h
  split_ifs at h with hp
  · have hn : (none : Port (n+1)) ∈
        ({rightPort g (labelAt g p),leftPort g (labelAt g ⟨p.val+1,hp⟩)}:Finset _) := by
      rw [h]
      simp
    simp [rightPort,leftPort] at hn
  · have hpLast : p=Fin.last n := by
      apply Fin.ext
      have := p.isLt
      change p.val=n
      omega
    rcases pair_eq_cases (by simp : (some (y,b+1):Port (n+1)) ≠ none) h with ⟨hr,_⟩ | ⟨hr,_⟩
    · unfold rightPort at hr
      have hl : labelAt g p=y := congrArg Prod.fst (Option.some.inj hr)
      have hc : g.color (labelAt g p)+1=b+1 := congrArg Prod.snd (Option.some.inj hr)
      rw [hl] at hc
      have hpy : g.pos y=p := by rw [←hl,pos_labelAt]
      exact ⟨⟨hpy.trans hpLast,add_right_cancel hc⟩,hpLast⟩
    · simp [rightPort] at hr

theorem tailFiber_bondAt (g : Deck 2 (n+1)) (y : Fin (n+1)) (b : ZMod 2)
    (h : tailFiber y b g) : bondAt g (Fin.last n)=tailBond y b := by
  rcases h with ⟨hp,hc⟩
  rw [bondAt]
  have hn : ¬(Fin.last n).val+1<n+1 := by simp
  rw [dite_eq_right hn]
  rw [←hp,labelAt_pos]
  simp [rightPort,tailBond,hc]

theorem tailBond_mem_iff (g : Deck 2 (n+1)) (y : Fin (n+1)) (b : ZMod 2) :
    tailBond y b ∈ bondSet g ↔ tailFiber y b g := by
  unfold bondSet
  simp only [mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨p,h⟩
    exact (bondAt_tail_forward g p y b h).1
  · intro h
    exact ⟨Fin.last n,tailFiber_bondAt g y b h⟩

theorem bond_has_shape (B : Bond (n+1)) (g : Deck 2 (n+1)) (hB : B∈bondSet g) :
    (∃ x y : Fin (n+1), x≠y ∧ ∃ a b : ZMod 2, B=pairBond x y a b) ∨
      (∃ y : Fin (n+1), ∃ b : ZMod 2, B=tailBond y b) := by
  rcases mem_image.mp hB with ⟨p,_,hp⟩
  rw [←hp]
  unfold bondAt
  split_ifs with h
  · left
    let x := labelAt g p
    let y := labelAt g ⟨p.val+1,h⟩
    have hn : x≠y := by
      intro he
      have hv := congrArg g.pos he
      simp only [x,y,pos_labelAt] at hv
      have hval := congrArg Fin.val hv
      change p.val=p.val+1 at hval
      omega
    exact ⟨x,y,hn,g.color x,g.color y,rfl⟩
  · right
    exact ⟨labelAt g p,g.color (labelAt g p),rfl⟩


/-- Actual nonempty bond condition as a finite subspace of signed decks. -/
abbrev BondFiber (B : Bond (n+1)) := {g : Deck 2 (n+1) // B∈bondSet g}

theorem exists_fiberCut (B : Bond (n+1)) (g : BondFiber B) :
    ∃ p, bondAt g.1 p=B := by
  rcases mem_image.mp g.2 with ⟨p,_,hp⟩
  exact ⟨p,hp⟩

def fiberCut (B : Bond (n+1)) (g : BondFiber B) : Fin (n+1) :=
  Classical.choose (exists_fiberCut B g)

theorem fiberCut_spec (B : Bond (n+1)) (g : BondFiber B) :
    bondAt g.1 (fiberCut B g)=B :=
  Classical.choose_spec (exists_fiberCut B g)

theorem allowed_subset (g : Deck 2 (n+1)) (k : Fin (n+1)) :
    allowedSet g k ⊆ bondSet g := by
  intro B hB
  rcases mem_image.mp hB with ⟨p,_,hp⟩
  exact mem_image.mpr ⟨p,mem_univ p,hp⟩

theorem allowed_of_neCut (B : Bond (n+1)) (g : BondFiber B) (k : Fin (n+1))
    (hk:k≠fiberCut B g) : B∈allowedSet g.1 k := by
  apply mem_image.mpr
  refine ⟨fiberCut B g,mem_erase.mpr ⟨Ne.symm hk,mem_univ _⟩,fiberCut_spec B g⟩

def fiberFlip (B : Bond (n+1)) (g : BondFiber B) (k : Fin n) : BondFiber B :=
  let j := skip (fiberCut B g) k
  ⟨g.1.flip j 1, by
    apply allowed_subset _ j
    rw [allowedSet_flip]
    exact allowed_of_neCut B g j (skip_ne _ _)⟩

def pairFullEquiv (x y : Fin (n+1)) (hxy:x≠y) (a b : ZMod 2) :
    BondFiber (pairBond x y a b) ≃ Deck 2 n where
  toFun g := deleteDeck g.1 y
  invFun g := ⟨expandPair x y hxy a b g,
    (pairBond_mem_iff _ x y hxy a b).mpr (expandPair_mem x y hxy a b g)⟩
  left_inv g := Subtype.ext (expand_deletePair x y hxy a b g.1
    ((pairBond_mem_iff _ x y hxy a b).mp g.2))
  right_inv g := delete_expandPair _ _ _ _ _ g

theorem pairFullEquiv_flip (x y : Fin (n+1)) (hxy:x≠y) (a b : ZMod 2)
    (g : BondFiber (pairBond x y a b)) (k : Fin n) :
    pairFullEquiv x y hxy a b (fiberFlip _ g k) =
      (pairFullEquiv x y hxy a b g).flip k 1 := by
  let B := pairBond x y a b
  let c := fiberCut B g
  let j := skip c k
  have hh := bondAt_pair_forward g.1 c x y hxy a b (fiberCut_spec B g)
  have hdb : (g.1.pos y).val=c.val ∨ (g.1.pos y).val=c.val+1 := by
    rcases hh.1 with ⟨hxy',_,_⟩ | ⟨hyx',_,_⟩
    · right
      rw [hh.2]
      omega
    · left
      rw [hh.2]
      omega
  obtain ⟨hj,hcut⟩ := compressedCut_eq_unskip j (g.1.pos y) c hdb (skip_ne c k)
  rw [unskip_skip] at hcut
  change deleteDeck (g.1.flip j 1) y = (deleteDeck g.1 y).flip k 1
  rw [deleteDeck_flip g.1 y j 1 hj,hcut]

def tailFullEquiv (y : Fin (n+1)) (b : ZMod 2) :
    BondFiber (tailBond y b) ≃ Deck 2 n where
  toFun g := deleteDeck g.1 y
  invFun g := ⟨insertDeck g y (Fin.last n) b, (tailBond_mem_iff _ y b).mpr (by simp [tailFiber])⟩
  left_inv g := by
    rcases g with ⟨g,hg⟩
    apply Subtype.ext
    have hh := (tailBond_mem_iff g y b).mp hg
    change insertDeck (deleteDeck g y) y (Fin.last n) b=g
    rw [←hh.1,←hh.2]
    exact insert_deleteDeck g y
  right_inv g := delete_insertDeck _ _ _ _

theorem tailFullEquiv_flip (y : Fin (n+1)) (b : ZMod 2)
    (g : BondFiber (tailBond y b)) (k : Fin n) :
    tailFullEquiv y b (fiberFlip _ g k) = (tailFullEquiv y b g).flip k 1 := by
  let B := tailBond y b
  let c := fiberCut B g
  let j := skip c k
  have hh := bondAt_tail_forward g.1 c y b (fiberCut_spec B g)
  have hdb : (g.1.pos y).val=c.val ∨ (g.1.pos y).val=c.val+1 :=
    Or.inl (congrArg Fin.val (hh.1.1.trans hh.2.symm))
  obtain ⟨hj,hcut⟩ := compressedCut_eq_unskip j (g.1.pos y) c hdb (skip_ne c k)
  rw [unskip_skip] at hcut
  change deleteDeck (g.1.flip j 1) y = (deleteDeck g.1 y).flip k 1
  rw [deleteDeck_flip g.1 y j 1 hj,hcut]

/-- Unconditional graph isomorphism for every actual nonempty signed bond
fibre. The allowed original flips are precisely all smaller burnt flips. -/
theorem bondFiber_graphEquiv (B : Bond (n+1)) (hB : Nonempty (BondFiber B)) :
    ∃ e : BondFiber B ≃ Deck 2 n,
      ∀ (g : BondFiber B) (k : Fin n), e (fiberFlip B g k)=(e g).flip k 1 := by
  obtain ⟨g⟩ := hB
  rcases bond_has_shape B g.1 g.2 with ⟨x,y,hxy,a,b,h⟩ | ⟨y,b,h⟩
  · subst B
    exact ⟨pairFullEquiv x y hxy a b,pairFullEquiv_flip _ _ _ _ _⟩
  · subst B
    exact ⟨tailFullEquiv y b,tailFullEquiv_flip _ _⟩

end
end Pancake
