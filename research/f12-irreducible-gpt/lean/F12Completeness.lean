module
public import F12NoEmbed
public import F12Topology
public import F12Dynamics
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Instances.Matrix
@[expose] public section
noncomputable section
open scoped BigOperators Matrix
open Set Matrix
namespace HybridGPT

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 4000000

theorem su_continuous : Continuous su := by
  apply continuous_matrix
  intro i j
  by_cases hj:j=0
  · simp [su,hj,continuous_apply]
  · by_cases hi:i=0
    · simp [su,hj,hi]
      exact ((continuous_apply (1:Q)):Continuous (fun u:Ket Q=>u 1)).star
    · simp [su,hj,hi]
      exact ((continuous_apply (0:Q)):Continuous (fun u:Ket Q=>u 0)).star

theorem qMap_continuous (a:Vec P) :
    Continuous (fun u:Ket Q=>qMap PB1 (su u) a) := by
  have h : Continuous (fun u:Ket Q=>su u*decode PB1 a*(su u)ᴴ) :=
    (su_continuous.matrix_mul continuous_const).matrix_mul su_continuous.matrix_conjTranspose
  exact (coordL PB1).continuous_of_finiteDimensional.comp h

theorem rot_continuous (a:Vec D) :
    Continuous (fun zw:ℂ × ℂ =>rot zw.1 zw.2 a) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [rot] <;> fun_prop

/-- All elements of the chosen local symmetry group have real coefficient matrices. -/
def actionMatrix (T:L→ₗ[ℝ]L) : Vec (LI × LI) :=
  fun ij=>T (Pi.single ij.2 1) ij.1

def localActionCoeffs : Set (Vec (LI × LI)) :=
  {M | ∃T:L→ₗ[ℝ]L,AllowedLocal T ∧ M=actionMatrix T}

theorem actionCoeffs_image :
    localActionCoeffs = (fun p:(Ket Q) × (ℂ × ℂ)=>
      actionMatrix (lMap (su p.1) p.2.1 p.2.2)) ''
      ({u|UnitKet u} ×ˢ ({z|Circle z} ×ˢ {w|Circle w})) := by
  ext M
  constructor
  · rintro ⟨_,⟨u,z,w,hu,hz,hw,rfl⟩,rfl⟩
    exact ⟨(u,z,w),⟨hu,hz,hw⟩,rfl⟩
  · rintro ⟨⟨u,z,w⟩,⟨hu,hz,hw⟩,rfl⟩
    exact ⟨_,⟨u,z,w,hu,hz,hw,rfl⟩,rfl⟩

theorem actionCoeffs_continuous :
    Continuous (fun p:(Ket Q) × (ℂ × ℂ)=>
      actionMatrix (lMap (su p.1) p.2.1 p.2.2)) := by
  apply continuous_pi
  intro ij
  unfold actionMatrix lMap
  simp only [tenMap,LinearMap.coe_mk,AddHom.coe_mk]
  refine continuous_finsetSum _ fun kl _=>?_ 
  have hq : Continuous (fun p:(Ket Q) × (ℂ × ℂ)=>
      qMap PB1 (su p.1) (Pi.single kl.1 1) ij.1.1) :=
    (continuous_apply ij.1.1).comp ((qMap_continuous _).comp continuous_fst)
  have hg : Continuous (fun p:(Ket Q) × (ℂ × ℂ)=>
      rot p.2.1 p.2.2 (Pi.single kl.2 1) ij.1.2) :=
    (continuous_apply ij.1.2).comp ((rot_continuous _).comp continuous_snd)
  exact (hq.mul hg).mul continuous_const

/-- The physically chosen local group is compact and connected in coefficient
topology. It is not supplied by an arbitrary abstract transitivity axiom. -/
theorem local_group_connected : IsPreconnected localActionCoeffs := by
  rw [actionCoeffs_image]
  exact (ket_preconnected.prod (circle_preconnected.prod circle_preconnected)).image _
    actionCoeffs_continuous.continuousOn

theorem local_group_compact : IsCompact localActionCoeffs := by
  rw [actionCoeffs_image]
  exact (unitKet_compact.prod (circle_compact.prod circle_compact)).image actionCoeffs_continuous

theorem localAction_nonempty : localActionCoeffs.Nonempty :=
  ⟨_,LinearMap.id,allowed_id,rfl⟩

theorem local_group_isConnected : IsConnected localActionCoeffs :=
  ⟨localAction_nonempty,local_group_connected⟩

/-- Separation using the *full* order-unit effect interval, not an assumed
restricted collection of measurements. -/
theorem state_of_all_effects {x:L} (hn:normL x=1)
    (h:∀e:L,Effect e→0≤dotL e x) : x∈omegaL := by
  by_contra hx
  obtain ⟨f,u,hbelow,habove⟩:=geometric_hahn_banach_closed_point
    (convex_convexHull ℝ lGen) local_compact.isClosed hx
  let a:L:=fun i=>f (Pi.single i 1)
  have hf (y:L) : f y=dotL a y := by
    exact congrArg (fun m:L→ₗ[ℝ]ℝ =>m y) (linear_eq_dot f.toLinearMap)
  let R:ℝ:=1+|u|+∑ i,|a i|
  have hR:0<R := by
    unfold R
    positivity
  let e:L:=(1/R) • (u • unitE-a)
  have hes (y:L) (hy:normL y=1) : dotL e y=(u-f y)/R := by
    unfold e
    rw [dotL_smul,dotL_sub,dotL_smul,unitE_eval,hy,←hf]
    ring
  have he:Effect e := by
    intro y hy
    rw [hes y (local_norm hy)]
    refine ⟨div_nonneg (by linarith [hbelow y hy]) hR.le,?_⟩
    have hfy : |f y|≤∑ i,|a i| := by
      rw [hf y,dotL_apply]
      calc
        _≤∑ i,|a i*y i|:=Finset.abs_sum_le_sum_abs _ _
        _≤∑ i,|a i|:=by
          apply Finset.sum_le_sum; intro i hi
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left (local_abs hy i) (abs_nonneg _)).trans_eq (mul_one _)
    apply (div_le_iff₀ hR).mpr
    unfold R
    nlinarith [le_abs_self u,neg_abs_le (f y)]
  have hz:=h e he
  rw [hes x hn] at hz
  exact (div_neg_of_neg_of_pos (by linarith [habove]) hR).not_ge hz

def condB (e:L) (x:AB) : L := fun j=>∑ i,e i*x (i,j)
def condA (f:L) (x:AB) : L := fun i=>∑ j,f j*x (i,j)

theorem condB_eval (e f:L) (x:AB) : dotL f (condB e x)=prodEval e f x := by
  change (∑ j:LI, f j*(∑ i:LI,e i*x (i,j))) = ∑ p:LI×LI,e p.1*f p.2*x p
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj; ring

theorem condA_eval (e f:L) (x:AB) : dotL e (condA f x)=prodEval e f x := by
  change (∑ i:LI, e i*(∑ j:LI,f j*x (i,j))) = ∑ p:LI×LI,e p.1*f p.2*x p
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj; ring

/-- Every positive-probability outcome on Alice conditions to an admissible Bob
state under arbitrary unrestricted effects. -/
theorem condB_state {e:L} (he:Effect e) {x:AB} (hx:x∈joint)
    (hp:0<prodEval e unitE x) :
    ((1/prodEval e unitE x):ℝ) • condB e x∈omegaL := by
  apply state_of_all_effects
  · rw [map_smul,smul_eq_mul,←unitE_eval,condB_eval]
    field_simp [hp.ne']
  · intro f hf
    simp only [map_smul,smul_eq_mul,condB_eval]
    exact mul_nonneg (one_div_nonneg.mpr hp.le) (product_nonnegative_on_joint he hf x hx)

theorem condA_state {f:L} (hf:Effect f) {x:AB} (hx:x∈joint)
    (hp:0<prodEval unitE f x) :
    ((1/prodEval unitE f x):ℝ) • condA f x∈omegaL := by
  apply state_of_all_effects
  · rw [map_smul,smul_eq_mul,←unitE_eval,condA_eval]
    field_simp [hp.ne']
  · intro e he
    simp only [map_smul,smul_eq_mul,condA_eval]
    exact mul_nonneg (one_div_nonneg.mpr hp.le) (product_nonnegative_on_joint he hf x hx)

theorem local_marginal_B {x:AB} (hx:x∈joint) : condB unitE x∈omegaL := by
  have h:prodEval unitE unitE x=1:=(prodEval_unit x).trans (joint_norm hx)
  simpa [h] using condB_state unitE_effect hx (by rw [h]; norm_num)
theorem local_marginal_A {x:AB} (hx:x∈joint) : condA unitE x∈omegaL := by
  have h:prodEval unitE unitE x=1:=(prodEval_unit x).trans (joint_norm hx)
  simpa [h] using condA_state unitE_effect hx (by rw [h]; norm_num)

#print axioms local_group_isConnected
#print axioms condB_state
end HybridGPT
