module
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Range
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace SunAdjacent
open List
set_option linter.unusedSimpArgs false

def score : List ℕ → ℤ
  | a::b::l => (a:ℤ)*b+score (b::l)
  | _ => 0

def Path (n a b:ℕ)(s:ℤ):Prop :=
  ∃ l:List ℕ,l.Perm (List.range' 1 n) ∧ l.head?=some a ∧ l.getLast?=some b ∧ score l=s

theorem score_append_singleton (l:List ℕ)(a b:ℕ)(hb:l.getLast?=some b):
    score (l ++ [a])=score l+(b:ℤ)*a := by
  induction l with
  | nil=>simp at hb
  | cons x l ih=>
    cases l with
    | nil=>simp at hb; subst b; simp [score]
    | cons y l=>
      change (x:ℤ)*y+score ((y::l)++[a])=(x:ℤ)*y+score (y::l)+(b:ℤ)*a
      rw [ih (by simpa using hb)]; ring

theorem score_reverse (l:List ℕ):score l.reverse=score l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    cases l with
    | nil=>rfl
    | cons b l=>
      rw [List.reverse_cons,score_append_singleton _ a b (by simp),ih]
      change score (b::l)+(b:ℤ)*a=(a:ℤ)*b+score (b::l)
      ring

theorem Path.reverse {n a b:ℕ}{s:ℤ}(h:Path n a b s):Path n b a s := by
  obtain ⟨l,hp,ha,hb,hs⟩:=h
  exact ⟨l.reverse,l.reverse_perm.trans hp,by simpa using hb,by simpa using ha,by rwa [score_reverse]⟩

theorem Path.append {n a b:ℕ}{s:ℤ}(h:Path n a b s):Path (n+1) a (n+1) (s+(b:ℤ)*(n+1)) := by
  obtain ⟨l,hp,ha,hb,hs⟩:=h
  refine ⟨l ++ [n+1],?_,?_,by simp,?_⟩
  · rw [List.range'_concat]
    simpa [Nat.add_comm] using hp.append_right [n+1]
  · rw [List.head?_append,ha]; rfl
  · rw [score_append_singleton _ _ _ hb,hs]; push_cast; ring

end SunAdjacent
