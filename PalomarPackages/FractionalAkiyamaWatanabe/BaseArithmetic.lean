module
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import ScalarStrong
@[expose] public section
namespace FractionalForest
open Finset BigOperators
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

abbrev Quad (n:ℕ) := Fin n × Fin n × Fin n × Fin n

def quadList {n:ℕ} (q:Quad n) : List (Fin n) :=
  [q.1,q.2.1,q.2.2.1,q.2.2.2]

def qcount {n:ℕ} (b:Fin n→Bool) (q:Quad n):ℕ :=
  ((quadList q).filter b).length

def good {n:ℕ} (b:Fin n→Bool) (cs:List (Quad n)):Bool :=
  cs.all (fun q=>qcount b q < 4)

def baseCycles : List (Quad 12) := [(0,1,9,3),(0,1,9,4),(0,1,9,6),(0,3,9,4),(0,3,9,6),(0,4,5,6),(0,4,8,6),(0,4,9,6),(2,10,5,11),(2,10,8,11),(4,5,6,8),(4,5,6,9),(4,5,7,8),(4,5,10,8),(4,5,11,8),(4,8,6,9),(5,6,8,7),(5,6,8,10),(5,6,8,11),(5,7,8,10),(5,7,8,11),(5,10,8,11)]
def baseEdges : List (Fin 12 × Fin 12) := [(0,1),(0,3),(0,4),(0,6),(1,9),(2,10),(2,11),(3,9),(4,5),(4,8),(4,9),(5,6),(5,7),(5,10),(5,11),(6,8),(6,9),(7,8),(8,10),(8,11)]
def baseW (i:Fin 12):ℕ := (![4,2,1,2,4,5,4,2,5,4,2,2]:Fin 12→ℕ) i

def baseWeight (b:Fin 12→Bool):ℕ := ∑ i, if b i then baseW i else 0



def bit {n:ℕ}(b:Fin n→Bool)(i:Fin n):ℕ := if b i then 1 else 0

theorem bit_le {n:ℕ}(b:Fin n→Bool)(i:Fin n) : bit b i≤1 := by simp [bit]; split <;> omega

theorem qcount_bits {n:ℕ}(b:Fin n→Bool)(q:Quad n) :
    qcount b q = bit b q.1+bit b q.2.1+bit b q.2.2.1+bit b q.2.2.2 := by
  cases h1:b q.1 <;> cases h2:b q.2.1 <;> cases h3:b q.2.2.1 <;> cases h4:b q.2.2.2 <;>
    simp [qcount,quadList,bit,h1,h2,h3,h4]

theorem qgood {n:ℕ}{b:Fin n→Bool}{cs:List (Quad n)} (h:good b cs=true) (q:Quad n)(hq:q∈cs) :
    bit b q.1+bit b q.2.1+bit b q.2.2.1+bit b q.2.2.2≤3 := by
  have h' : qcount b q<4 := of_decide_eq_true (List.all_eq_true.mp h q hq)
  rw [qcount_bits] at h'
  omega

theorem baseWeight_bits (b:Fin 12→Bool) : baseWeight b = ∑i,baseW i*bit b i := by
  unfold baseWeight
  apply Finset.sum_congr rfl
  intro i _
  cases h:b i <;> simp [bit,h]

theorem base_certificate (b:Fin 12→Bool)(h:good b baseCycles=true):baseWeight b≤23 := by
  let x := bit b
  have hx0 : x 0≤1 := bit_le b 0
  have hx1 : x 1≤1 := bit_le b 1
  have hx2 : x 2≤1 := bit_le b 2
  have hx3 : x 3≤1 := bit_le b 3
  have hx4 : x 4≤1 := bit_le b 4
  have hx5 : x 5≤1 := bit_le b 5
  have hx6 : x 6≤1 := bit_le b 6
  have hx7 : x 7≤1 := bit_le b 7
  have hx8 : x 8≤1 := bit_le b 8
  have hx9 : x 9≤1 := bit_le b 9
  have hx10 : x 10≤1 := bit_le b 10
  have hx11 : x 11≤1 := bit_le b 11
  have hC0 : x 0+x 1+x 9+x 3≤3 := qgood h (0,1,9,3) (by decide)
  have hC1 : x 0+x 1+x 9+x 4≤3 := qgood h (0,1,9,4) (by decide)
  have hC2 : x 0+x 1+x 9+x 6≤3 := qgood h (0,1,9,6) (by decide)
  have hC3 : x 0+x 3+x 9+x 4≤3 := qgood h (0,3,9,4) (by decide)
  have hC4 : x 0+x 3+x 9+x 6≤3 := qgood h (0,3,9,6) (by decide)
  have hC5 : x 0+x 4+x 5+x 6≤3 := qgood h (0,4,5,6) (by decide)
  have hC6 : x 0+x 4+x 8+x 6≤3 := qgood h (0,4,8,6) (by decide)
  have hC7 : x 0+x 4+x 9+x 6≤3 := qgood h (0,4,9,6) (by decide)
  have hC8 : x 2+x 10+x 5+x 11≤3 := qgood h (2,10,5,11) (by decide)
  have hC9 : x 2+x 10+x 8+x 11≤3 := qgood h (2,10,8,11) (by decide)
  have hC10 : x 4+x 5+x 6+x 8≤3 := qgood h (4,5,6,8) (by decide)
  have hC11 : x 4+x 5+x 6+x 9≤3 := qgood h (4,5,6,9) (by decide)
  have hC12 : x 4+x 5+x 7+x 8≤3 := qgood h (4,5,7,8) (by decide)
  have hC13 : x 4+x 5+x 10+x 8≤3 := qgood h (4,5,10,8) (by decide)
  have hC14 : x 4+x 5+x 11+x 8≤3 := qgood h (4,5,11,8) (by decide)
  have hC15 : x 4+x 8+x 6+x 9≤3 := qgood h (4,8,6,9) (by decide)
  have hC16 : x 5+x 6+x 8+x 7≤3 := qgood h (5,6,8,7) (by decide)
  have hC17 : x 5+x 6+x 8+x 10≤3 := qgood h (5,6,8,10) (by decide)
  have hC18 : x 5+x 6+x 8+x 11≤3 := qgood h (5,6,8,11) (by decide)
  have hC19 : x 5+x 7+x 8+x 10≤3 := qgood h (5,7,8,10) (by decide)
  have hC20 : x 5+x 7+x 8+x 11≤3 := qgood h (5,7,8,11) (by decide)
  have hC21 : x 5+x 10+x 8+x 11≤3 := qgood h (5,10,8,11) (by decide)
  let A := x 0+x 9
  have hA : A≤2 := by dsimp [A]; omega
  let B := x 4+x 6
  have hB : B≤2 := by dsimp [B]; omega
  let C := x 5+x 8
  have hC : C≤2 := by dsimp [C]; omega
  let D := x 10+x 11
  have hD : D≤2 := by dsimp [D]; omega
  let L := x 1+x 3
  have hL : L≤2 := by dsimp [L]; omega
  let E := x 2
  have hE : E≤1 := by dsimp [E]; omega
  let Fv := x 7
  have hFv : Fv≤1 := by dsimp [Fv]; omega
  have hA2 : A=2→B+L≤1 := by dsimp [A,B,C,D,L,E,Fv]; omega
  have hB2 : B=2→A+C≤1 := by dsimp [A,B,C,D,L,E,Fv]; omega
  have hC2 : C=2→B+D+Fv≤1 := by dsimp [A,B,C,D,L,E,Fv]; omega
  have hD2 : D=2→C+E≤1 := by dsimp [A,B,C,D,L,E,Fv]; omega
  have hL2 : L=2→A≤1 := by dsimp [A,B,C,D,L,E,Fv]; omega
  have H := base_scalar_strong A B C D L E Fv hA hB hC hD hL hE hFv hA2 hB2 hC2 hD2 hL2
  dsimp [A,B,C,D,L,E,Fv] at H
  rw [baseWeight_bits]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change 4*x 0+ (2*x 1+ (1*x 2+ (2*x 3+ (4*x 4+ (5*x 5+ (4*x 6+ (2*x 7+ (5*x 8+ (4*x 9+ (2*x 10+2*x 11))))))))))≤23
  omega

theorem base_total : ∑ i, baseW i = 37 := by decide +kernel

end FractionalForest
