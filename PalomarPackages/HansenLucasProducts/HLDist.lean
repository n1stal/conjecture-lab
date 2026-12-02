module
public import HLDegree
@[expose] public section
namespace HL
open scoped BigOperators
open Finset

set_option maxHeartbeats 1500000

def tag (r i : ℕ) : ℕ := if i < r then i+1 else 0

def absN (a b : ℕ) : ℕ := (a-b)+(b-a)

def distN (r i j : ℕ) : ℕ :=
  absN (i-r) (j-r) + if tag r i=tag r j then 0 else 1

def adjN (r i j : ℕ) : Prop := edgeN (r+1) i j ∨ edgeN (r+1) j i

lemma absN_symm (a b : ℕ) : absN a b=absN b a := by unfold absN; omega
lemma absN_triangle (a b c : ℕ) : absN a c ≤ absN a b+absN b c := by
  unfold absN; omega
lemma absN_of_le {a b:ℕ} (h:a ≤ b) : absN a b=b-a := by unfold absN; omega
lemma absN_self (a:ℕ) : absN a a=0 := by simp [absN]

lemma distN_self (r i:ℕ) : distN r i i=0 := by simp [distN,absN]
lemma distN_symm (r i j:ℕ) : distN r i j=distN r j i := by
  unfold distN
  rw [absN_symm]
  by_cases h:tag r i=tag r j
  · simp [h]
  · simp [h,Ne.symm h]
lemma distN_triangle (r i j k:ℕ) : distN r i k ≤ distN r i j+distN r j k := by
  have h := absN_triangle (i-r) (j-r) (k-r)
  unfold distN
  by_cases h1:tag r i=tag r j <;> by_cases h2:tag r j=tag r k <;> by_cases h3:tag r i=tag r k <;>
    simp [h1,h2,h3] at * <;> omega

lemma distN_edge {r i j:ℕ} (he:edgeN (r+1) i j) : distN r i j=1 := by
  unfold edgeN at he
  unfold distN tag absN
  by_cases h:j ≤ r
  · have hi:i < r:=by omega
    by_cases hj:j < r
    · simp [hi,hj,show i-r=0 by omega,show j-r=0 by omega,show i≠j by omega]
    · simp [hi,hj,show i-r=0 by omega,show j-r=0 by omega]
  · have hi:r ≤ i:=by omega
    have hji:j-r=(i-r)+1:=by omega
    simp [not_lt_of_ge hi,show ¬j < r by omega,hji]

lemma distN_adj {r i j:ℕ} (he:adjN r i j) : distN r i j=1 := by
  rcases he with h|h
  · exact distN_edge h
  · rw [distN_symm]
    exact distN_edge h

/-- Paths in the actual ordered-edge kite graph, with length counted by edges.
Both endpoints lie in range n. -/
inductive WalkLen (n r : ℕ) : ℕ→ℕ→ℕ→Prop
  | nil {i : ℕ} (hi:i < n) : WalkLen n r i i 0
  | cons {i j k d:ℕ} (hi:i < n) (hj:j < n) (he:adjN r i j) (w:WalkLen n r j k d) :
      WalkLen n r i k (d+1)

lemma walk_bound {n r i j d:ℕ} (w:WalkLen n r i j d) : distN r i j ≤ d := by
  induction w with
  | nil hi => simp [distN_self]
  | @cons i j k d hi hj he w ih =>
      have h:=distN_triangle r i j k
      rw [distN_adj he] at h
      omega

lemma WalkLen.append {n r i j k a b:ℕ} (w:WalkLen n r i j a) (v:WalkLen n r j k b) :
    WalkLen n r i k (a+b) := by
  induction w with
  | nil hi => simpa using v
  | @cons i j m d hi hj he w ih =>
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using WalkLen.cons hi hj he (ih v)

lemma edge_walk {n r i j:ℕ} (hi:i < n) (hj:j < n) (he:adjN r i j) : WalkLen n r i j 1 :=
  WalkLen.cons hi hj he (WalkLen.nil hj)

lemma WalkLen.reverse {n r i j d:ℕ} (w:WalkLen n r i j d) : WalkLen n r j i d := by
  induction w with
  | nil hi => exact WalkLen.nil hi
  | @cons i j k d hi hj he w ih =>
      have he' : adjN r j i := he.symm
      exact ih.append (edge_walk hj hi he')

lemma tail_walk (n r i d:ℕ) (_hi:r ≤ i) (hn:i+d < n) : WalkLen n r i (i+d) d := by
  induction d with
  | zero => exact WalkLen.nil (by omega)
  | succ d ih =>
      have w:=ih (by omega)
      have hE : edgeN (r+1) (i+d) (i+d+1) := by unfold edgeN; omega
      have w' := edge_walk (n:=n) (r:=r) (i:=i+d) (j:=i+d+1) (by omega) (by omega) (Or.inl hE)
      simpa [Nat.add_assoc] using w.append w'

lemma distN_walk_ordered (n r i j:ℕ) (hi:i < n) (hj:j < n) (hr:r < n) (hij:i ≤ j) :
    WalkLen n r i j (distN r i j) := by
  by_cases heq:i=j
  · subst j; rw [distN_self]; exact WalkLen.nil hi
  by_cases hjr:j ≤ r
  · have hE:edgeN (r+1) i j:=by unfold edgeN; omega
    rw [distN_edge hE]
    exact edge_walk hi hj (Or.inl hE)
  · by_cases hir:i < r
    · have hE:edgeN (r+1) i r:=by unfold edgeN; omega
      have w:=edge_walk (n:=n) (r:=r) hi hr (Or.inl hE)
      have w' := tail_walk n r r (j-r) le_rfl (by omega)
      have h1:r+(j-r)=j:=by omega
      rw [h1] at w'
      have h2:distN r i j=1+(j-r):=by
        unfold distN tag absN
        simp [hir,show ¬j < r by omega,show i-r=0 by omega]
        omega
      rw [h2]
      exact w.append w'
    · have hri:r ≤ i:=by omega
      have w:=tail_walk n r i (j-i) hri (by omega)
      rw [show i+(j-i)=j by omega] at w
      have h2:distN r i j=j-i:=by
        unfold distN tag absN
        simp [hir,show ¬j < r by omega]
        omega
      rwa [h2]

lemma distN_walk (n r i j:ℕ) (hi:i < n) (hj:j < n) (hr:r < n) :
    WalkLen n r i j (distN r i j) := by
  by_cases hij:i ≤ j
  · exact distN_walk_ordered n r i j hi hj hr hij
  · rw [distN_symm]
    exact (distN_walk_ordered n r j i hj hi hr (by omega)).reverse

/-- This establishes that distN is exactly the shortest-path length in the kite. -/
theorem distance_fidelity (n r i j:ℕ) (hi:i < n) (hj:j < n) (hr:r < n) :
    WalkLen n r i j (distN r i j) ∧
    ∀ d, WalkLen n r i j d → distN r i j ≤ d :=
  ⟨distN_walk n r i j hi hj hr,fun _ w=>walk_bound w⟩

end HL
