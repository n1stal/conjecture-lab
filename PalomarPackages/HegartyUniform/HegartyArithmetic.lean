module

public import Mathlib.Data.Int.Basic

@[expose] public section

namespace HegartyArithmetic

/-- The first three steps of the strengthened Case 1 stability argument. All
    quantities are integer cardinalities or endpoints; K dominates rounding
    and one-sided-dilate error terms. -/
theorem stage1
    (n K gP gN g1 g2 g3 lP lN m a gamma : ℤ)
    (hK : 0 ≤ K) (hn : 2*K < n)
    (_hgP : 0 ≤ gP) (hgN : 0 ≤ gN)
    (_hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) (_hg3 : 0 ≤ g3)
    (hgamma : 0 ≤ gamma)
    (hlow : 8*(gP+gN)+n-K ≤ 32*m)
    (hup : 32*m ≤ 8*(gP-gamma)+max 0 (4*n-24*a)+K)
    (ha : n ≤ 8*a)
    (hsplit : gP = g1+g2+g3) (h3 : g3 ≤ gamma)
    (hlP : lP ≤ gN+g3+K)
    (hlSum : gP+gN-K ≤ 4*(lP+lN))
    (hlN : 4*lN ≤ 4*gN+g1+K) :
    8*(gN+gamma) ≤ 2*K ∧ gN ≤ K ∧ gamma ≤ K ∧ g3 ≤ K ∧
      24*a ≤ 3*n+2*K ∧ lP ≤ 3*K ∧ g2 ≤ 20*K := by
  have hmax : max 0 (4*n-24*a) ≤ n := by omega
  have hsum : 8*(gN+gamma) ≤ 2*K := by omega
  have hpos : 0 < 4*n-24*a := by omega
  omega

/-- The fourth stability step, after covering the central interval by the
    dense lower-quarter sumset, gives an absolute bound on the leading gap. -/
theorem stage2
    (n K J gP gN g1 m : ℤ)
    (hK : 0 ≤ K) (hJ : 0 ≤ J) (hn : 2*(K+J) < n)
    (hgN : 0 ≤ gN)
    (hlow : 8*(gP+gN)+n-K ≤ 32*m)
    (hup : 128*m ≤ 32*gP+max 0 (4*n-24*g1)+J) :
    24*g1 ≤ 4*K+J ∧ g1 ≤ K+J := by
  have hpos : 0 < 4*n-24*g1 := by omega
  omega

/-- Counting the symmetric difference from the source template once all
    endpoint and hole bounds have been established. -/
theorem finish
    (n K J gP gN g1 g2 g3 lP lN qP qN m a e h i dist : ℤ)
    (_hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hgs : gP = g1+g2+g3)
    (hgN : gN ≤ K) (hg1 : g1 ≤ K+J) (hg2 : g2 ≤ 20*K) (hg3 : g3 ≤ K)
    (ha : 24*a ≤ 3*n+2*K)
    (hgP0 : 0 ≤ gP) (_hgN0 : 0 ≤ gN)
    (hm : 8*(gP+gN)+n-K ≤ 32*m)
    (hls : 4*(lP+lN) ≤ gP+gN+K)
    (hqs : 2*(qP+qN) ≤ gP+gN+K)
    (he : 32*e ≤ 32*gP+8*a-n+K)
    (hi : 32*i ≤ n+K)
    (hh : h=i-m+e)
    (hd : dist=gP+gN+lP+lN+qP+qN+e+h) :
    dist ≤ 200*(K+J) := by
  omega

#print axioms stage1
#print axioms stage2
#print axioms finish

end HegartyArithmetic
