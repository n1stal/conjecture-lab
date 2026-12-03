module
public import BellAlgebra
public import FacetGeometry
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Tactic.FinCases
@[expose] public section
namespace BellOrdinary
open scoped BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

abbrev K := Option (I × Fin 3)
abbrev Small := K → K → ℝ

def oneCode (a : I → O) : K → ℝ
 | none => 1
 | some (x,c) => if (a x).val = c.val then 1 else 0

def readCode (x:I) (a:O) : (K → ℝ) →ₗ[ℝ] ℝ where
  toFun z := if h:a.val < 3 then z (some (x,⟨a.val,h⟩)) else z none - ∑c:Fin 3,z (some (x,c))
  map_add' f g := by
    by_cases h:a.val<3 <;> simp [h,Finset.sum_add_distrib]; ring
  map_smul' t f := by
    by_cases h:a.val<3 <;> simp [h,Finset.mul_sum,mul_sub]

theorem read_one (a:I→O) (x:I) (u:O) :
    readCode x u (oneCode a) = if u=a x then 1 else 0 := by
  fin_cases u <;> generalize ht : a x = t <;> fin_cases t <;>
    simp [readCode,oneCode,Fin.sum_univ_three,ht]

def liftSmall : Small →ₗ[ℝ] Beh where
  toFun z := fun x y a b => readCode x a (fun k => readCode y b (z k))
  map_add' z z' := by
    funext x y a b
    change readCode x a (fun k => readCode y b (z k + z' k)) = _
    simp only [map_add]
    exact (readCode x a).map_add _ _
  map_smul' t z := by
    funext x y a b
    change readCode x a (fun k => readCode y b (t • z k)) = _
    simp only [map_smul]
    exact (readCode x a).map_smul _ _

theorem det_in_range (a b : I→O) : deterministic a b ∈ LinearMap.range liftSmall := by
  use fun k => (oneCode a k) • oneCode b
  funext x y u v
  change readCode x u (fun k => readCode y v (oneCode a k • oneCode b)) = _
  simp only [map_smul,smul_eq_mul,read_one]
  by_cases h:v=b y
  · simp [h,deterministic,read_one]
  · simp [h,deterministic]
    exact (readCode x u).map_zero

theorem upperRange : Module.finrank ℝ (LinearMap.range liftSmall) ≤ 961 := by
  calc
    _ ≤ Module.finrank ℝ Small := LinearMap.finrank_range_le _
    _ = 961 := by
      change Module.finrank ℝ (K → (K → ℝ))=961
      rw [Module.finrank_pi_fintype,Module.finrank_pi]
      simp [K,I]

def fullVertices : Set Beh := {z | ∃ a b:I→O, z=deterministic a b}
def fullLocal : Set Beh := convexHull ℝ fullVertices

def projE : Beh →ₗ[ℝ] HLSmells.E where
  toFun p := fun e => HLSmells.eqProb p e.1 e.2
  map_add' p q := by funext e; simp [HLSmells.eqProb,Finset.sum_add_distrib]
  map_smul' c p := by funext e; simp [HLSmells.eqProb,Finset.mul_sum]

def scFull : Beh →ₗ[ℝ] ℝ := HLSmells.sc.comp projE
def mass : Beh →ₗ[ℝ] ℝ where
  toFun p := ∑a:O,∑b:O,p 0 0 a b
  map_add' p q := by simp [Finset.sum_add_distrib]
  map_smul' c p := by simp [Finset.mul_sum]

theorem scFull_eval (p:Beh) : scFull p = HLSmells.score (HLSmells.eqProb p) := by
  change HLSmells.sc _ = _; rw [HLSmells.sc_eval]; rfl

theorem mass_det (a b:I→O) : mass (deterministic a b) = 1 := by
  change (∑u:O,∑v:O, if u = a 0 ∧ v = b 0 then (1:ℝ) else 0) = _
  have hh (u:O) : (∑v:O, if u = a 0 ∧ v = b 0 then (1:ℝ) else 0) =
       if u=a 0 then (1:ℝ) else 0 := by
    by_cases h:u=a 0 <;> simp [h]
  simp_rw [hh];simp

theorem all_valid : ∀ p∈fullLocal, scFull p ≤ 5 := by
  apply convexHull_min _ (convex_halfSpace_le scFull.isLinear 5)
  rintro _ ⟨a,b,rfl⟩
  change scFull (deterministic a b)≤5
  rw [scFull_eval,eqprob_det]
  exact HLSmells.classical_bound a b

theorem all_mass : ∀p∈fullLocal, mass p=1 := by
  apply convexHull_min _ (convex_hyperplane mass.isLinear 1)
  rintro _ ⟨a,b,rfl⟩; exact mass_det a b
theorem all_in_range : ∀p∈fullLocal, p∈LinearMap.range liftSmall := by
  apply convexHull_min _ (LinearMap.range liftSmall).convex
  rintro _ ⟨a,b,rfl⟩;exact det_in_range a b
theorem det_local (a b:I→O) : deterministic a b ∈ fullLocal :=
  (subset_convexHull ℝ fullVertices) ⟨a,b,rfl⟩
def fullFace : Set Beh := {p|p∈fullLocal ∧ scFull p = 5}

theorem span_local_range : vectorSpan ℝ fullLocal ≤ LinearMap.range liftSmall := by
  rw [vectorSpan_def]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,ha,b,hb,rfl⟩
  exact Submodule.sub_mem _ (all_in_range _ ha) (all_in_range _ hb)
theorem span_local_ker : vectorSpan ℝ fullLocal ≤ LinearMap.ker mass := by
  rw [vectorSpan_def]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,ha,b,hb,rfl⟩
  change mass (a-b)=0;rw [map_sub,all_mass a ha,all_mass b hb,sub_self]
theorem span_face_ker : vectorSpan ℝ fullFace ≤ LinearMap.ker scFull := by
  rw [vectorSpan_def]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,b,hb,rfl⟩
  change scFull (a-b)=0;rw [map_sub,ha.2,hb.2,sub_self]

theorem local_at_most : Module.finrank ℝ (vectorSpan ℝ fullLocal) ≤ 960 := by
  have hlt : vectorSpan ℝ fullLocal < LinearMap.range liftSmall := lt_of_le_of_ne span_local_range (by
    intro heq
    let w:=deterministic (fun _=>0) (fun _=>0)
    have hm : w∈vectorSpan ℝ fullLocal := heq.symm ▸ det_in_range _ _
    have hz:=span_local_ker hm
    change mass w=0 at hz
    rw [show mass w=1 from mass_det _ _] at hz
    exact one_ne_zero hz)
  have h:=Submodule.finrank_lt_finrank_of_lt hlt
  exact (Nat.le_pred_of_lt h).trans (Nat.pred_le_pred upperRange)

end
end BellOrdinary


