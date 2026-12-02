module

public import LadderFamilySeparator
public import LadderStandard

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace VerkamaSharp
noncomputable section
open D5.S3.Combinatorics.Permutation.Verkama62Local

def cadj {r : ℕ} (a b : Role r) : Prop :=
  standardLadderAdj a.1.val b.1.val a.2 b.2

theorem cadj_symm {r : ℕ} (a b : Role r) : cadj a b ↔ cadj b a := by
  unfold cadj standardLadderAdj
  aesop

theorem cadj_no_triangle {r : ℕ} (a b c : Role r) :
    ¬ (cadj a b ∧ cadj b c ∧ cadj a c) := by
  obtain ⟨i,u⟩ := a; obtain ⟨j,v⟩ := b; obtain ⟨l,w⟩ := c
  cases u <;> cases v <;> cases w <;>
    simp [cadj,standardLadderAdj] <;> omega

theorem cadj_two {r : ℕ} (hr : 2 ≤ r) (a : Role r) :
    ∃ b c : Role r, b ≠ c ∧ cadj a b ∧ cadj a c := by
  obtain ⟨i,v⟩ := a
  let j : Fin r := if h : i.val+1<r then ⟨i.val+1,h⟩ else ⟨i.val-1,by have := i.isLt; omega⟩
  have hj : j.val=i.val+1 ∨ j.val+1=i.val := by
    dsimp [j]
    split
    · left; rfl
    · right; change i.val-1+1=i.val; have := i.isLt; omega
  refine ⟨(i,!v),(j,v),?_,?_,?_⟩
  · intro h
    have h' := congrArg Prod.fst h
    have h'' := congrArg Fin.val h'
    change i.val=j.val at h''
    omega
  · cases v <;> simp [cadj,standardLadderAdj]
  · simp only [cadj,standardLadderAdj]
    right; exact ⟨by omega,True.intro⟩

/-- Deleting any one vertex of a ladder cannot disconnect its two sides. -/
theorem cadj_cut {r : ℕ} (hr : 2 ≤ r) (w : Role r) (P : Role r → Prop)
    (hs : ∀ a b : Role r, a ≠ w → b ≠ w → cadj a b → (P a ↔ P b)) :
    ∀ a b : Role r, a ≠ w → b ≠ w → (P a ↔ P b) := by
  let v := !w.2
  have hv : ∀ i : Fin r, (i,v) ≠ w := by
    intro i h
    have he := congrArg Prod.snd h
    change (!w.2) = w.2 at he
    cases w.2 <;> simp_all
  let z : Fin r := ⟨0,by omega⟩
  have hrail : ∀ i : Fin r, P (i,v) ↔ P (z,v) := by
    have haux : ∀ n : ℕ, ∀ i : Fin r, i.val=n → (P (i,v) ↔ P (z,v)) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro i hi
        by_cases hn : n=0
        · have hz : i=z := Fin.ext (hi.trans hn)
          rw [hz]
        · let j : Fin r := ⟨n-1,by have := i.isLt; omega⟩
          have hj : j.val < n := by dsimp [j]; omega
          have he : cadj (i,v) (j,v) := by
            unfold cadj standardLadderAdj
            right; refine ⟨Or.inr ?_,rfl⟩
            change j.val+1=i.val
            dsimp [j]; omega
          exact (hs _ _ (hv i) (hv j) he).trans (ih _ hj _ rfl)
    intro i
    exact haux _ i rfl
  have hwhole (a : Role r) (ha : a ≠ w) : P a ↔ P (z,v) := by
    obtain ⟨i,b⟩ := a
    by_cases h : b=v
    · subst b; exact hrail i
    · exact (hs _ _ ha (hv i) (Or.inl ⟨rfl,h⟩)).trans (hrail i)
  intro a b ha hb
  exact (hwhole a ha).trans (hwhole b hb).symm

/-- A crossing edge at a separator has either A_h as its left endpoint, or
is the unique B_h–A_(h+1) edge. -/
theorem cross_cut {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N)
    (h : Fin N) (hu : UpSwap k N h.val) (a b : Role N)
    (ha : a.1.val ≤ h.val) (hb : h.val < b.1.val)
    (he : roleEdge hk hN a b) :
    a=(h,false) ∨ (a=(h,true) ∧ b.1.val=h.val+1 ∧ b.2=false) := by
  obtain ⟨i,u⟩ := a; obtain ⟨j,v⟩ := b
  change i.val ≤ h.val at ha
  change h.val < j.val at hb
  cases u <;> cases v
  · rw [AA_edge] at he
    have hi : i.val<j.val := by omega
    have hs : (indexSwap k N j).val < (indexSwap k N i).val := by omega
    have hh := (swap_inv_iff hk i j hi).mp hs
    have hh' : i=h := Fin.ext (by omega)
    exact Or.inl (congrArg (fun x => (x,false)) hh')
  · rw [cross_edge] at he
    have hc := swap_val_close (k:=k) i
    apply Or.inl
    have e : i=h := by
      apply Fin.ext
      by_contra hn
      have hi : i.val+1=h.val := by omega
      have hs : (indexSwap k N i).val=i.val+1 := by omega
      exact no_adjacent_up hk hi ((swap_up_iff hk i).mp hs) hu
    rw [e]
  · rw [edge_symm hk hN,cross_edge] at he
    have hi : i=h := Fin.ext (by omega)
    have hj : j.val=h.val+1 := by omega
    exact Or.inr ⟨congrArg (fun x => (x,true)) hi,hj,rfl⟩
  · exact False.elim ((BB_edge hk hN i j) he)

theorem separator_triangle {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N)
    (h j : Fin N) (hu : UpSwap k N h.val) (hj : j.val=h.val+1) :
    roleEdge hk hN (h,false) (h,true) ∧
    roleEdge hk hN (h,false) (j,false) ∧
    roleEdge hk hN (h,true) (j,false) := by
  have hd : DownSwap k j.val := ⟨by rw [hj];exact hu.1,by omega⟩
  have hsh := swap_val_up h hu
  have hsj := swap_val_down hk j hd
  rw [cross_edge,AA_edge,edge_symm hk hN (h,true) (j,false),cross_edge]
  omega
end
end VerkamaSharp
