module
public import SparseBlocks

@[expose] public section
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PPTBoundary
noncomputable section
variable {K : Type*} [DecidableEq K]

/-- Two disjoint two-by-two blocks, arbitrary nonnegative residual diagonal. -/
theorem blocks_psd {p q r s : K} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) {t : ℝ} (ht : 0 ≤ t) (hu : 2*t ≤ 1)
    (d : K → ℝ) (hd : ∀ i, 0 ≤ d i)
    (dp : d p = 4*t^2) (dq : d q = 1) (dr : d r = 1) (ds : d s = 1) :
    (diagonal (fun i => (d i : ℂ)) + sym p q (-2*t) + sym r s (-2*t)).PosSemidef := by
  let g : K → ℂ := fun i => if i=p ∨ i=q ∨ i=r ∨ i=s then 0 else (d i:ℂ)
  have hg : (diagonal g).PosSemidef := by
    apply PosSemidef.diagonal
    intro i; change (0:ℂ) ≤ if i=p ∨ i=q ∨ i=r ∨ i=s then 0 else (d i:ℂ)
    split <;> first | exact le_rfl | exact_mod_cast hd i
  have h1 := rankPair_psd hpq (-2*t) 1
  have h2 := secondPair_psd hrs ht hu
  have hbase : diagonal (fun i => (d i:ℂ)) =
      diagonal g + cell p (4*t^2)+cell q 1+cell r 1+cell s 1 := by
    ext i j; by_cases hij : i=j
    · subst j
      by_cases hip : i=p <;> by_cases hiq : i=q <;> by_cases hir : i=r <;> by_cases his : i=s <;>
        simp_all [g,cell,Matrix.single_apply,eq_comm]
    · have hzero (v : K) : ¬(v=i ∧ v=j) := fun h => hij (h.1.symm.trans h.2)
      simp [Matrix.diagonal_apply,cell,Matrix.single_apply,hij,hzero]
  rw [hbase]
  convert (hg.add h1).add h2 using 1
  rw [show (-2*t)^2=4*t^2 by ring,one_pow,mul_one]
  abel

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
abbrev key (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) (i j : Fin 3) : I × J := (a i,b j)

def diagR (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) (t : ℝ) (z : I × J) : ℝ :=
  if z=key a b 0 0 then 4*t^2 else if z=key a b 1 2 ∨ z=key a b 2 1 then 1-t else 1

/-- The exhibited unnormalized ordinary PPT state. -/
def raw (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) (t : ℝ) : Matrix (I×J) (I×J) ℂ :=
  diagonal (fun i => (diagR a b t i : ℂ)) + sym (key a b 0 0) (key a b 1 1) (-2*t) +
    sym (key a b 0 2) (key a b 2 0) (-2*t)

theorem diagR_nn (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) {t : ℝ} (hu : 2*t ≤ 1) (i) :
    0 ≤ diagR a b t i := by unfold diagR; split_ifs <;> first | positivity | linarith

theorem raw_psd (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) {t : ℝ} (ht : 0 ≤ t) (hu : 2*t ≤ 1) :
    (raw a b t).PosSemidef := by
  apply blocks_psd _ _ _ _ _ _ ht hu _ (diagR_nn a b hu)
  all_goals simp [key,diagR,Prod.ext_iff]

theorem raw_pt_psd (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) {t : ℝ} (ht : 0 ≤ t) (hu : 2*t ≤ 1) :
    (HildebrandPhysical.pt (raw a b t)).PosSemidef := by
  unfold raw
  change (HildebrandPhysical.pt (diagonal _) + HildebrandPhysical.pt (sym _ _ _) +
    HildebrandPhysical.pt (sym _ _ _)).PosSemidef
  rw [pt_diagonal',pt_sym,pt_sym]
  change (diagonal _ + sym (key a b 1 0) (key a b 0 1) (-2*t) +
    sym (key a b 2 2) (key a b 0 0) (-2*t)).PosSemidef
  rw [show sym (key a b 2 2) (key a b 0 0) (-2*t) =
      sym (key a b 0 0) (key a b 2 2) (-2*t) by unfold sym; rw [add_comm]]
  rw [add_right_comm]
  apply blocks_psd _ _ _ _ _ _ ht hu _ (diagR_nn a b hu)
  all_goals simp [key,diagR,Prod.ext_iff]

#print axioms raw_psd
#print axioms raw_pt_psd
end
end PPTBoundary
