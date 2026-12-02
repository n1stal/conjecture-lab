module
public import MizziModel
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
@[expose] public section
namespace Mizzi
open SimpleGraph

theorem odd_walk_or_coloring {I : Type*} (G : SimpleGraph I) :
    (∃ (v : I) (p : G.Walk v v), p.length%2=1) ∨
      (∃ color : I→Bool, ∀ i j, G.Adj i j → color i≠color j) := by
  classical
  by_cases h : ∃ (v : I) (p : G.Walk v v), p.length%2=1
  · exact Or.inl h
  · right
    let S : Setoid I := ⟨G.Reachable,⟨fun _=>Reachable.rfl,fun h=>h.symm,fun h h' => h.trans h'⟩⟩
    let rep (i : I) : I := (Quotient.mk S i).out
    have hr (i : I) : G.Reachable (rep i) i := Quotient.exact (Quotient.out_eq (Quotient.mk S i))
    let p (i : I) : G.Walk (rep i) i := Classical.choice (hr i)
    let color := fun i => decide ((p i).length%2=0)
    refine ⟨color,?_⟩
    intro i j hij he
    have hre : rep i = rep j := congrArg Quotient.out (Quotient.sound (s := S) hij.reachable)
    let wi := p i
    let wj := (p j).copy hre.symm rfl
    let w : G.Walk (rep i) (rep i) := wi.append ((Walk.cons hij wj.reverse))
    apply h
    refine ⟨_,w,?_⟩
    have hp : (p i).length%2 = (p j).length%2 := by
      dsimp [color] at he
      by_cases hi : (p i).length%2=0 <;> by_cases hj : (p j).length%2=0 <;>
        simp [hi,hj] at he <;> omega
    dsimp [w,wi,wj]
    simp only [Walk.length_append,Walk.length_cons,Walk.length_reverse,Walk.length_copy]
    omega

theorem odd_walk_has_cycle {I : Type*} (G : SimpleGraph I)
    (h : ∃ (v : I) (p : G.Walk v v), p.length%2=1) :
    ∃ k : ℕ, 3≤k ∧ k%2=1 ∧ HasCycle G.Adj k := by
  classical
  let P := fun k => k%2=1 ∧ ∃ (v : I) (p : G.Walk v v), p.length=k
  have hP : ∃ k, P k := by
    obtain ⟨v,p,hp⟩ := h
    exact ⟨p.length,hp,v,p,rfl⟩
  let k := Nat.find hP
  obtain ⟨hk,v,p,hp⟩ := Nat.find_spec hP
  have hk0 : 0<k := by omega
  have hd (i : Fin k) : p.getVert i.val ≠ p.getVert (i.val+1) := by
    exact (p.adj_getVert_succ (by omega)).ne
  have h3 : 3≤k := by
    by_contra hn
    have he : k=1 := by omega
    have hi := hd ⟨0,hk0⟩
    have h1 : p.length=1 := hp.trans he
    have h2 := p.getVert_length
    rw [h1] at h2
    exact hi (by simpa using h2.symm)
  let f := fun i : Fin k => p.getVert i.val
  refine ⟨k,h3,hk,hk0,f,?_,?_⟩
  · intro i j he
    by_contra hij
    have hne : i.val≠j.val := fun h => hij (Fin.ext h)
    wlog hlt : i.val<j.val generalizing i j
    · exact this (i:=j) (j:=i) he.symm (Ne.symm hij) (Ne.symm hne) (by omega)
    have hrr : p.getVert i.val=p.getVert j.val := he
    let a := (p.drop i.val).take (j.val-i.val)
    have ha : (p.drop i.val).getVert (j.val-i.val)=p.getVert j.val := by
      rw [Walk.drop_getVert]
      congr 1
      omega
    let a' := a.copy rfl (ha.trans hrr.symm)
    let b := (p.drop j.val).append ((p.take i.val).copy rfl hrr)
    have hla : a'.length=j.val-i.val := by
      dsimp [a',a]
      rw [Walk.length_copy,Walk.take_length,Walk.drop_length]
      omega
    have hlb : b.length=k-(j.val-i.val) := by
      dsimp [b]
      rw [Walk.length_append,Walk.drop_length,Walk.length_copy,Walk.take_length]
      omega
    have hmin (l : ℕ) (hl : l<k) : ¬P l := fun h => (Nat.find_min' hP h).not_gt hl
    by_cases haodd : a'.length%2=1
    · exact hmin a'.length (by omega) ⟨haodd,_,a',rfl⟩
    · have hbodd : b.length%2=1 := by omega
      exact hmin b.length (by omega) ⟨hbodd,_,b,rfl⟩
  · intro i
    dsimp [f]
    have h := p.adj_getVert_succ (i:=i.val) (by omega)
    by_cases he : i.val+1=k
    · have h2 := p.getVert_length
      rw [hp] at h2
      rw [he,h2] at h
      simpa [next,he] using h
    · have hl : i.val+1<k := by omega
      simpa [next,Nat.mod_eq_of_lt hl] using h

theorem coloring_or_odd_cycle {I : Type*} (G : SimpleGraph I) :
    (∃ color : I→Bool, ∀ i j, G.Adj i j → color i≠color j) ∨
      (∃ k : ℕ, 3≤k ∧ k%2=1 ∧ HasCycle G.Adj k) := by
  rcases odd_walk_or_coloring G with h|h
  · exact Or.inr (odd_walk_has_cycle G h)
  · exact Or.inl h
end Mizzi
