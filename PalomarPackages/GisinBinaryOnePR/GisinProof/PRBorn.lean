module
public import GisinProof.PRQuantum
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AllPartialPR
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 3000000
def rowDir (q:ℝ)(N m r j:ℕ)(alice:Bool) : Vec3 :=
  ⟨radius q N r*(azimuth m j).x,
   if alice then radius q N r*(azimuth m j).y else -radius q N r*(azimuth m j).y,
   height q N r,by
     have h := (azimuth m j).unit
     have hlat := height_radius_unit q N r
     have hp := congrArg (fun z:ℝ => radius q N r^2*z) h
     cases alice <;> simp <;> nlinarith [hp,hlat]⟩

theorem rowDir_opposite {q:ℝ} (hq:0<q) {N m r:ℕ}(hm:0<m)(hr:r≤2*N)
    (alice:Bool) :
    rowDir q N m r (2*m) alice =
      neg3 (rowDir q N m (2*N-r) 0 alice) := by
  obtain ⟨hx,hy⟩:=az_last hm
  have hu:=radius_mirror hq N r hr
  have hh:=height_mirror hq N r hr
  ext <;> cases alice <;> simp [rowDir,neg3,hx,hy,hu,hh] <;> ring

/-- Upward directed probability; reflection makes the two party orientations
    numerically identical. -/
theorem formula_grid_up {q:ℝ}(hq:0<q)(N m r j k:ℕ)(alice:Bool) :
    bornFormula q (rowDir q N m r j alice)
      (rowDir q N m (r+1) k (!alice)) true false =
    trans q*radius q N r*radius q N (r+1)*
      (1-dot2 (azimuth m j) (azimuth m k))/4 := by
  have hz:=hardy_zero hq N r
  cases alice <;>
    simp [bornFormula,rowDir,signR,dot2] <;> linarith

theorem formula_grid_same {q:ℝ}(hq:0<q)(N m r j:ℕ)(alice:Bool) :
    bornFormula q (rowDir q N m r j alice)
      (rowDir q N m (r+1) j (!alice)) true false=0 := by
  rw [formula_grid_up hq]
  have h : dot2 (azimuth m j) (azimuth m j)=1 := by
    unfold dot2
    nlinarith [(azimuth m j).unit]
  rw [h]
  ring

theorem formula_end_north (q:ℝ)(N m j:ℕ) :
    bornFormula q (rowDir q N m (2*N) j true) pole3 true false+
    bornFormula q (rowDir q N m (2*N) j true) pole3 false true =
      (1-height q N (2*N))/2 := by
  rw [formula_neq]
  simp [rowDir,pole3]

theorem formula_end_south {q:ℝ}(hq:0<q)(N m j:ℕ) :
    bornFormula q (neg3 pole3) (rowDir q N m 0 j true) true false+
    bornFormula q (neg3 pole3) (rowDir q N m 0 j true) false true =
      (1-height q N (2*N))/2 := by
  rw [formula_neq]
  have hh:=height_mirror hq N 0 (by omega)
  simp [rowDir,neg3,pole3] at *
  linarith

#print axioms formula_grid_up
end AllPartialPR
