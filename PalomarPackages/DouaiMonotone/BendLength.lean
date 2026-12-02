module
public import Bend

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix Classical
variable {k:Nat}

/-- Lattice length of the segment joining two integral normals. -/
def dualLength (u z:L k) : ℕ :=
  (univ:Finset (Dim k)).gcd (fun i=>(u i-z i).natAbs)

/-- The canonical bending integer is exactly the lattice length
of the edge joining the two supporting normals (zero if equal). -/
theorem bend_eq_dualLength (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {w:Finset (L k)}
    (N:WallNeighbors F w) {u z:L k}
    (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) :
    bend P F w N=(dualLength u z:ℤ) := by
  have hnon:=bend_nonneg P F hray N hu hz
  have h₁ : (bend P F w N).natAbs∣dualLength u z := by
    unfold dualLength
    apply Finset.dvd_gcd
    intro i _
    rw [normal_difference_dual P F hray N hu hz i,Int.natAbs_mul]
    exact dvd_mul_right _ _
  have h₂ : dualLength u z∣(bend P F w N).natAbs := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.natAbs_of_nonneg hnon,bend_eq_dot P F hray N hu hz]
    unfold dotI
    apply Finset.dvd_sum
    intro i hi
    apply dvd_mul_of_dvd_left
    have h : dualLength u z∣(u i-z i).natAbs := Finset.gcd_dvd hi
    exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)
  have he:=Nat.dvd_antisymm h₁ h₂
  rw [←he,Int.natAbs_of_nonneg hnon]

#print axioms bend_eq_dualLength
end DouaiBarycentric


