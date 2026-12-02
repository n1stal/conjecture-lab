module

public import FieldInvariant
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section

namespace ThieryField
open ThieryHSOP
variable {K F : Type*} [hK : Field K] [hF : Field F] [hAlg : Algebra K F]
open scoped BigOperators

noncomputable def evalLine {n : ℕ} (x : Edge (Fin n)→F) :
    GraphPoly K n →ₐ[K] Polynomial F :=
  MvPolynomial.aeval (fun e=> Polynomial.C (x e)*Polynomial.X)

theorem evalLine_edgePoly {n : ℕ} (x : Edge (Fin n)→F) (j : ℕ) :
    evalLine (K:=K) x (edgePoly K n j) = Polynomial.C (edgePower x j)*Polynomial.X^j := by
  unfold evalLine edgePoly edgePower
  simp only [map_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  rw [map_pow,MvPolynomial.aeval_X,mul_pow,←map_pow]

theorem evalLine_starLinear {n : ℕ} (x : Edge (Fin n)→F) (v : Fin n) :
    evalLine (K:=K) x (starLinear K n v) = Polynomial.C (star x v)*Polynomial.X := by
  unfold evalLine starLinear star
  simp only [map_sum,apply_ite,map_zero,MvPolynomial.aeval_X]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  split <;> simp_all

theorem evalLine_starPoly {n : ℕ} (x : Edge (Fin n)→F) (j : ℕ) :
    evalLine (K:=K) x (starPoly K n j) = Polynomial.C (starPower x j)*Polynomial.X^j := by
  unfold starPoly starPower
  simp only [map_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  rw [map_pow,evalLine_starLinear,mul_pow,←map_pow]

theorem evalLine_parameter_constant {n : ℕ} (x : Edge (Fin n)→F)
    (he : ∀ j:ℕ, 0<j → j≤(n-1).choose 2 → edgePower x j=0)
    (hs : ∀ j:ℕ, 0<j → j≤n → starPower x j=0)
    {p : GraphPoly K n} (hp : p∈parameterAlgebra K n) :
    ∃ c:F, evalLine (K:=K) x p=Polynomial.C c := by
  unfold parameterAlgebra at hp
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    rcases hp with ⟨j,hj,hjlt,rfl⟩ | ⟨j,hj,hjlt,rfl⟩
    · exact ⟨0,by simp [evalLine_edgePoly,he j hj hjlt]⟩
    · exact ⟨0,by simp [evalLine_starPoly,hs j hj hjlt]⟩
  | algebraMap c =>
    exact ⟨algebraMap K F c, by rw [AlgHom.commutes]; rfl⟩
  | add p q hp hq ihp ihq =>
    obtain ⟨a,ha⟩ := ihp
    obtain ⟨b,hb⟩ := ihq
    exact ⟨a+b,by rw [map_add,ha,hb,map_add]⟩
  | mul p q hp hq ihp ihq =>
    obtain ⟨a,ha⟩ := ihp
    obtain ⟨b,hb⟩ := ihq
    exact ⟨a*b,by rw [map_mul,ha,hb,map_mul]⟩

noncomputable def lineConstantHom {n : ℕ} (x : Edge (Fin n)→F) :
    parameterAlgebra K n →+* F :=
  Polynomial.constantCoeff.comp ((evalLine (K:=K) x).toRingHom.comp
    (parameterAlgebra K n).val.toRingHom)

theorem lineConstant_compat {n : ℕ} (x : Edge (Fin n)→F)
    (he : ∀ j:ℕ, 0<j → j≤(n-1).choose 2 → edgePower x j=0)
    (hs : ∀ j:ℕ, 0<j → j≤n → starPower x j=0) :
    (algebraMap F (Polynomial F)).comp (lineConstantHom (K:=K) x) =
      (evalLine (K:=K) x).toRingHom.comp (algebraMap (parameterAlgebra K n) (GraphPoly K n)) := by
  apply RingHom.ext
  intro a
  obtain ⟨c,hc⟩ := evalLine_parameter_constant (K:=K) x he hs a.property
  change Polynomial.C ((evalLine (K:=K) x (a:GraphPoly K n)).coeff 0) = evalLine (K:=K) x (a:GraphPoly K n)
  simp [hc]

/-- A polynomial whose image on the zero-parameter line is nonconstant
cannot be integral over the proposed parameter algebra. -/
theorem not_integral_of_nonconstant_line {n : ℕ} (x : Edge (Fin n)→F)
    (he : ∀ j:ℕ, 0<j → j≤(n-1).choose 2 → edgePower x j=0)
    (hs : ∀ j:ℕ, 0<j → j≤n → starPower x j=0)
    (p : GraphPoly K n) (hdeg : 0 < (evalLine (K:=K) x p).natDegree) :
    ¬ IsIntegral (parameterAlgebra K n) p := by
  rintro ⟨q,hq,hqeval⟩
  have hm := Polynomial.map_aeval_eq_aeval_map (lineConstant_compat (K:=K) x he hs) q p
  change Polynomial.aeval p q=0 at hqeval
  rw [hqeval,map_zero] at hm
  have hf : (q.map (lineConstantHom (K:=K) x)).comp (evalLine (K:=K) x p)=0 := by
    rw [Polynomial.comp_eq_aeval]
    exact hm.symm
  rcases Polynomial.comp_eq_zero_iff.mp hf with hz | ⟨_,hc⟩
  · exact (hq.map (lineConstantHom (K:=K) x)).ne_zero hz
  · rw [hc,Polynomial.natDegree_C] at hdeg
    omega

end ThieryField
