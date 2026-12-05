module
public import UniCesaroDeterminantRows

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset Matrix Polynomial
open scoped BigOperators Matrix Classical Polynomial

def rawDetMass {n M : ℕ} (q : Fin n→Fin M→ℝ) (σ : Fin n→Fin M) : ℝ :=
  baseTupleWeight q σ * (detOrientation n*(tupleChebMatrix σ).det)

theorem rawDetMass_sum {n M : ℕ} (q : Fin n→Fin M→ℝ) :
    ∑ σ : Fin n→Fin M, rawDetMass q σ = detOrientation n*(meanChebMatrix q).det := by
  rw [det_avgRowMatrix,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  unfold rawDetMass
  ring

theorem lawEval_eq_weighted_tuple {a : ℝ} {n M : ℕ} (law : RowLaw a n M)
    (f : Fin M→ℝ) (x : ℝ) :
    lawEval law f x =
      ∑ σ : Fin n→Fin M, law.mass σ*(∑ b,f b*(tupleAtomPoly σ b).eval x) := by
  unfold lawEval
  simp_rw [lawAtomPoly_eval,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Exact determinant-linear row law. The expected actual interpolation
coefficient vector is the unique solution of the discrete mean moment
system. The support consists only of the specified nearby actual rows. -/
theorem exists_rowLaw {a : ℝ} {n M : ℕ} (ha : a<1/4)
    (q : Fin n→Fin M→ℝ) (hq : ∀j b,0≤q j b)
    (hpos : ∀j,∃b,0<q j b)
    (hsupp : ∀j b,0<q j b→|chebAngle b-chebAngle j|≤a*Real.pi/(n:ℝ)) :
    ∃ law : RowLaw a n M,
      ∀ f : Fin M→ℝ,∃ c : Fin n→ℝ,
        (∀ x : ℝ,lawEval law f x=∑ k,c k*(chebPoly k.val).eval x) ∧
        (∀ j, ∑ k,(∑ b,q j b*Real.cos ((k.val:ℝ)*chebAngle b))*c k =
          ∑ b,q j b*f b) := by
  classical
  have hnear (σ : Fin n→Fin M) (h : 0<baseTupleWeight q σ) : NearTuple a σ := by
    intro i
    exact hsupp i (σ i) (baseTupleWeight_pos_of_pos q hq σ h i)
  have hraw (σ : Fin n→Fin M) : 0≤rawDetMass q σ := by
    rcases (baseTupleWeight_nonneg q hq σ).eq_or_lt with hzero|hpositive
    · simp [rawDetMass,←hzero]
    · exact (mul_pos hpositive (oriented_tupleDet_pos σ
        (nearTuple_strictMono ha (hnear σ hpositive)))).le
  let Z : ℝ := ∑ σ : Fin n→Fin M,rawDetMass q σ
  choose σ₀ hσ₀ using hpos
  have hw₀ := baseTupleWeight_pos q σ₀ hσ₀
  have hr₀ : 0<rawDetMass q σ₀ :=
    mul_pos hw₀ (oriented_tupleDet_pos σ₀ (nearTuple_strictMono ha (hnear σ₀ hw₀)))
  have hZ : 0<Z := hr₀.trans_le (Finset.single_le_sum (fun σ _=>hraw σ)
    (Finset.mem_univ σ₀))
  have hZeq : Z=detOrientation n*(meanChebMatrix q).det := rawDetMass_sum q
  have hdet : (meanChebMatrix q).det≠0 := by
    intro hz
    rw [hz,mul_zero] at hZeq
    exact (ne_of_gt hZ) hZeq
  let law : RowLaw a n M := {
    mass:=fun σ=>rawDetMass q σ/Z
    nonneg:=fun σ=>div_nonneg (hraw σ) hZ.le
    total:=by
      rw [←Finset.sum_div]
      change Z/Z=1
      exact div_self hZ.ne'
    near_of_pos:=by
      intro σ h
      apply hnear
      by_contra hn
      have hz : baseTupleWeight q σ=0 :=
        le_antisymm (le_of_not_gt hn) (baseTupleWeight_nonneg q hq σ)
      simp [rawDetMass,hz] at h }
  refine ⟨law,?_⟩
  intro f
  let c : Fin n→ℝ := fun k=>∑ σ,law.mass σ*tupleChebCoeffs σ f k
  refine ⟨c,?_,?_⟩
  · intro x
    rw [lawEval_eq_weighted_tuple]
    calc
      _ = ∑ σ : Fin n→Fin M,law.mass σ*
          (∑ k,tupleChebCoeffs σ f k*(chebPoly k.val).eval x) := by
        apply Finset.sum_congr rfl
        intro σ _
        rcases (law.nonneg σ).eq_or_lt with hz|hp
        · simp [←hz]
        · rw [tupleValue_cheb σ
            (nearTuple_strictMono ha (law.near_of_pos σ hp)) f x]
      _ = ∑ k,c k*(chebPoly k.val).eval x := by
        simp only [c,Finset.mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro σ _
        ring
  · have hterm (σ : Fin n→Fin M) (k : Fin n) :
        law.mass σ*tupleChebCoeffs σ f k =
          (detOrientation n*baseTupleWeight q σ*
            Matrix.cramer (tupleChebMatrix σ) (fun i=>f (σ i)) k)/Z := by
      rcases (baseTupleWeight_nonneg q hq σ).eq_or_lt with hz|hp
      · have hw : baseTupleWeight q σ=0:=hz.symm
        simp [law,rawDetMass,hw]
      · have hd := tupleChebDet_ne σ (nearTuple_strictMono ha (hnear σ hp))
        change rawDetMass q σ/Z * tupleChebCoeffs σ f k = _
        unfold rawDetMass tupleChebCoeffs
        field_simp [hZ.ne',hd]
        <;> ring
    have hceq (k : Fin n) : c k =
        Matrix.cramer (meanChebMatrix q) (fun i=>∑ b,q i b*f b) k/
          (meanChebMatrix q).det := by
      calc
        c k = ∑ σ : Fin n→Fin M,
            (detOrientation n*baseTupleWeight q σ*
              Matrix.cramer (tupleChebMatrix σ) (fun i=>f (σ i)) k)/Z := by
          unfold c
          exact Finset.sum_congr rfl (fun σ _=>hterm σ k)
        _ = (detOrientation n*(∑ σ : Fin n→Fin M,baseTupleWeight q σ*
            Matrix.cramer (tupleChebMatrix σ) (fun i=>f (σ i)) k))/Z := by
          rw [Finset.mul_sum,Finset.sum_div]
          apply Finset.sum_congr rfl
          intro σ _
          ring
        _ = (detOrientation n*
            Matrix.cramer (meanChebMatrix q) (fun i=>∑ b,q i b*f b) k)/Z := by
          rw [←cramer_avgRowMatrix q (chebMomentRows n M) f k]
        _ = _ := by
          rw [hZeq]
          field_simp [detOrientation_ne n,hdet]
    intro j
    simpa only [hceq,meanChebMatrix,avgRowMatrix,chebMomentRows]
      using normalized_cramer_equation (meanChebMatrix q)
        (fun i=>∑ b,q i b*f b) hdet j

#print axioms exists_rowLaw
end Erdos1991Cesaro.Uniform
