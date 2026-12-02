module

public import VerkamaGeometry

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace D5.S3.Combinatorics.Permutation.Verkama62Local

/-- A classical ladder-pattern occurrence, recursively described by the two
extreme points on each rung. Only the selected points are used in the
recursive northeast-geometry conditions, not the ambient permutation. -/
inductive LadderChain {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ℕ → Finset (Fin n) → Fin n → Fin n → Prop
  | base (y x : Fin n) (hyx : y < x) (hxy : π x < π y) :
      LadderChain π 1 {y,x} y x
  | step {r : ℕ} {T : Finset (Fin n)} (e : Double π T)
      (old : LadderChain π r T e.y e.x) :
      LadderChain π (r+1) (insert e.u (insert e.v T)) e.u e.v

def HasLadder {n : ℕ} (π : Equiv.Perm (Fin n)) (r : ℕ) : Prop :=
  ∃ T y x, LadderChain π r T y x

theorem LadderChain.endpoints {n : ℕ} {π : Equiv.Perm (Fin n)}
    {r : ℕ} {T : Finset (Fin n)} {y x : Fin n} (c : LadderChain π r T y x) :
    y ∈ T ∧ x ∈ T ∧ y < x ∧ π x < π y ∧
      (∀ i ∈ T, i ≤ x) ∧ (∀ i ∈ T, π i ≤ π y) := by
  cases c with
  | base y x h1 h2 =>
    refine ⟨by simp, by simp, h1,h2,?_,?_⟩
    · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl|rfl <;> omega
    · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl|rfl <;> omega
  | step e old =>
    exact ⟨by simp, by simp, e.hux.trans e.hxv, e.hvy.trans e.hyu,
      e.fresh.rightmost, e.fresh.topmost⟩

def Double.restrict {n : ℕ} {π : Equiv.Perm (Fin n)} {S T : Finset (Fin n)}
    (e : Double π S) (h : T ⊆ S) (hx : e.x ∈ T) (hy : e.y ∈ T) : Double π T where
  u := e.u
  v := e.v
  x := e.x
  y := e.y
  hx := hx
  hy := hy
  hu := fun hu => e.hu (h hu)
  hv := fun hv => e.hv (h hv)
  hxy := e.hxy
  hux := e.hux
  hxv := e.hxv
  hvy := e.hvy
  hyu := e.hyu
  old_left := fun i hi hne => e.old_left i (h hi) hne
  old_below := fun i hi hne => e.old_below i (h hi) hne

structure TerminalChain {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (r : ℕ) where
  T : Finset (Fin n)
  y : Fin n
  x : Fin n
  chain : LadderChain π r T y x
  sub : T ⊆ S
  top : ∀ i ∈ S, π i ≤ π y
  right : ∀ i ∈ S, i ≤ x

/-- A fresh chain of r+1 rungs has just extended its last double ear, so
the actual final three points and values of S are controlled. -/
structure FreshChain {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (r : ℕ) where
  oldS : Finset (Fin n)
  e : Double π oldS
  T : Finset (Fin n)
  oldChain : LadderChain π r T e.y e.x
  sub : T ⊆ oldS
  seq : S = insert e.u (insert e.v oldS)

def FreshChain.toTerminal {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    {r : ℕ} (t : FreshChain π S r) : TerminalChain π S (r+1) where
  T := insert t.e.u (insert t.e.v t.T)
  y := t.e.u
  x := t.e.v
  chain := by
    have he := t.oldChain.endpoints
    exact LadderChain.step (t.e.restrict t.sub he.2.1 he.1) t.oldChain
  sub := by
    intro i hi
    rw [t.seq]
    simp only [Finset.mem_insert] at hi ⊢
    rcases hi with rfl|rfl|hi
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (t.sub hi))
  top := by
    intro i hi; rw [t.seq] at hi; exact t.e.fresh.topmost i hi
  right := by
    intro i hi; rw [t.seq] at hi; exact t.e.fresh.rightmost i hi

theorem TerminalChain.hasLadder {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    {r : ℕ} (t : TerminalChain π S r) : HasLadder π r :=
  ⟨t.T,t.y,t.x,t.chain⟩

def TerminalChain.extend {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    {r : ℕ} (t : TerminalChain π S r) (e : Double π S) :
    FreshChain π (insert e.u (insert e.v S)) r := by
  have he := t.chain.endpoints
  have hx : e.x = t.x := by
    apply le_antisymm (t.right _ e.hx)
    by_cases hh : t.x = e.x
    · exact hh.le
    · exact (e.old_left _ (t.sub he.2.1) hh |>.trans e.hux).le
  have hy : e.y = t.y := by
    apply π.injective
    apply le_antisymm (t.top _ e.hy)
    by_cases hh : t.y = e.y
    · exact (congrArg π hh).le
    · exact (e.old_below _ (t.sub he.1) hh |>.trans e.hvy).le
  exact ⟨S,e,t.T,by simpa [hx,hy] using t.chain,t.sub,rfl⟩

def Double.initialChain {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (e : Double π S) : FreshChain π (insert e.u (insert e.v S)) 1 where
  oldS := S
  e := e
  T := {e.y,e.x}
  oldChain := LadderChain.base e.y e.x
    ((e.old_left _ e.hy e.hxy.symm).trans e.hux)
    ((e.old_below _ e.hx e.hxy).trans e.hvy)
  sub := by intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl|rfl
            · exact e.hy
            · exact e.hx
  seq := rfl

def initialSquareChain {n : ℕ} (π : Equiv.Perm (Fin n)) (a b c d : Fin n)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hcv : π c < π d) (hda : π d < π a) (hav : π a < π b) :
    FreshChain π {a,b,c,d} 1 := by
  let e : Double π {a,c} := {
    u := b, v := d, x := c, y := a,
    hx := by simp,
    hy := by simp,
    hu := by simp; omega,
    hv := by simp; omega,
    hxy := ne_of_gt (hab.trans hbc),
    hux := hbc,
    hxv := hcd,
    hvy := hda,
    hyu := hav,
    old_left := by intro i hi hn; simp only [Finset.mem_insert,Finset.mem_singleton] at hi
                   rcases hi with rfl|rfl
                   · exact hab
                   · exact (hn rfl).elim
    old_below := by intro i hi hn; simp only [Finset.mem_insert,Finset.mem_singleton] at hi
                    rcases hi with rfl|rfl
                    · exact (hn rfl).elim
                    · exact hcv
  }
  refine ⟨{a,c},e,{a,c},?_,Finset.Subset.rfl,?_⟩
  · exact LadderChain.base a c (hab.trans hbc) (hcv.trans hda)
  · ext i
    simp [e]
    tauto

end D5.S3.Combinatorics.Permutation.Verkama62Local
