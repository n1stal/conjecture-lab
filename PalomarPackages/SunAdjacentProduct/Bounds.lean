module
public import Complement
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace SunAdjacent

structure Bounds where
  cLo : ℤ
  cHi : ℤ
  aLo : ℤ
  aHi : ℤ

def base : Bounds := ⟨124,198,160,230⟩
def shift (n:ℤ):ℤ := (n+1)*(n-2)
def next (n:ℤ)(b:Bounds):Bounds :=
  ⟨b.aLo+n+1,b.cHi+(n+1)*(n-1),b.cLo+(n+1)*n,b.aHi+(n+1)*n⟩

structure Good (n:ℤ)(b:Bounds):Prop where
  n_ge : 9≤n
  positive : 0<b.cLo
  llo : n*(n-1)-2≤2*(b.aLo-b.cLo)
  lhi : 2*(b.aLo-b.cLo)≤n*(n-1)
  hlo : 0≤b.aHi-b.cHi
  hhi : b.aHi-b.cHi≤n*(n-2)
  width : shift n-1≤b.cHi-b.cLo
  power : 2*b.cLo≤b.cHi+shift n

theorem good_base : Good 9 base := by
  constructor <;> norm_num [base,shift]

theorem quadratic_nonneg {n:ℤ}(h:9≤n): n^2-5*n-4≥0 := by
  nlinarith [mul_nonneg (show 0≤n-9 by omega) (show 0≤n+4 by omega)]

theorem Good.next {n:ℤ}{b:Bounds}(h:Good n b):Good (n+1) (next n b) := by
  have hn:=h.n_ge
  have hL:=h.llo
  have hU:=h.lhi
  have hP:=h.positive
  have hHL:=h.hlo
  have hHU:=h.hhi
  have hW:=h.width
  have hM:=h.power
  unfold shift at hW hM
  have hq:=quadratic_nonneg hn
  constructor <;> try simp only [SunAdjacent.next,shift]
  · omega
  · nlinarith
  · nlinarith
  · nlinarith
  · linarith
  · nlinarith
  · nlinarith
  · nlinarith

-- All overlap inequalities needed by the two interval recurrences and
-- by the final union with the complemented family.
theorem Good.overlaps {n:ℤ}{b:Bounds}(h:Good n b):
    b.aLo+n+1≤b.cLo+(n+1)*(n-1) ∧
    b.aHi+n+1≤b.cHi+(n+1)*(n-1) ∧
    b.cLo+(n+1)*(n-1)≤b.aHi+n+2 ∧
    b.cLo≤b.aLo ∧ b.cHi≤b.aHi ∧ b.aLo≤b.cHi+1 ∧
    b.cLo+shift n≤b.cHi+1 ∧ 0≤shift n := by
  have hn:=h.n_ge
  have hL:=h.llo
  have hU:=h.lhi
  have hHL:=h.hlo
  have hHU:=h.hhi
  have hW:=h.width
  unfold shift at hW ⊢
  have hq:=quadratic_nonneg hn
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

#print axioms Good.next
#print axioms Good.overlaps
end SunAdjacent
