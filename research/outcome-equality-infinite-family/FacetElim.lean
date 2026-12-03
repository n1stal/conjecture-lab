module
public import SmellsCore
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
@[expose] public section
namespace HLSmells
open scoped BigOperators
structure Word where
  a : Nat
  b : Nat
def col (z:Nat) (i:I):O := ⟨(z / 4^i.val)%4, Nat.mod_lt _ (by decide)⟩
def hit (w:Word) (e:Cell):Bool := decide (col w.a e.1=col w.b e.2)
def isTight (w:Word):Prop:=loss (col w.a) (col w.b)=1
instance (w:Word):Decidable (isTight w):=inferInstanceAs (Decidable (_=1))
def linDet (h:Cell→ℝ) (w:Word):ℝ:=∑ e, if hit w e then h e else 0
structure Step where
  k : Cell
  u : Word
  v : Word
def ok (K:List Cell) (s:Step):Prop := isTight s.u ∧ isTight s.v ∧
  hit s.u s.k ≠ hit s.v s.k ∧ ∀ e:Cell,e=s.k ∨ e∈K ∨ hit s.u e=hit s.v e
instance (K:List Cell) (s:Step):Decidable (ok K s):=by unfold ok;infer_instance
def check (K:List Cell):List Step→Bool
  | [] => decide (∀e:Cell,e∈K)
  | s::ss => decide (ok K s) && check (s.k::K) ss

theorem kill (h:Cell→ℝ) (K:List Cell) (s:Step) (hs:ok K s)
    (hK:∀e∈K,h e=0) (hL:linDet h s.u=linDet h s.v):h s.k=0:=by
  have hd : (∑e:Cell, ((if hit s.u e then h e else 0)-(if hit s.v e then h e else 0)))=0:=by
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hL
  rw [Finset.sum_eq_single s.k] at hd
  · by_cases hu:hit s.u s.k=true <;>by_cases hv:hit s.v s.k=true <;>
      simp_all [ok]
  · intro e _ hek
    rcases hs.2.2.2 e with eh|em|hb
    · exact (hek eh).elim
    · simp [hK e em]
    · simp [hb]
  · simp

theorem complete (h:Cell→ℝ) (d:ℝ) (hh:∀w:Word,isTight w→linDet h w=d)
    (K:List Cell) (ss:List Step) (hK:∀e∈K,h e=0) (hc:check K ss=true):∀e,h e=0:=by
  induction ss generalizing K with
  | nil=>
    have he:∀e:Cell,e∈K:=of_decide_eq_true hc
    exact fun e=>hK e (he e)
  | cons s ss ih=>
    have hd:=Bool.and_eq_true_iff.mp hc
    have hs:ok K s:=of_decide_eq_true hd.1
    apply ih (s.k::K) _ hd.2
    intro e he
    rcases List.mem_cons.mp he with rfl|h0
    · exact kill _ _ _ hs hK ((hh _ hs.1).trans (hh _ hs.2.1).symm)
    · exact hK e h0
end HLSmells
