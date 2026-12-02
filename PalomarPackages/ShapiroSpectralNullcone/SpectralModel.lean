module
public import TriangleWeights
@[expose] public section
namespace ShapiroNullcone
open Equiv Matrix Polynomial ThieryHSOP
open ThieryField
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable (K:Type*) [hK:Field K]

abbrev SpectralRep (n d:ℕ):=Equiv.Perm (Fin n)→*Matrix (Fin d) (Fin d) K

def spectralMatrix (n d:ℕ) (ρ:SpectralRep K n d):Matrix (Fin d) (Fin d) (GraphPoly K n):=
  ∑ e:Edge (Fin n),(MvPolynomial.X e:GraphPoly K n) • (ρ (edgeSwap e)).map (MvPolynomial.C : K→+*GraphPoly K n)

def spectralCoeff (n d:ℕ) (ρ:SpectralRep K n d) (j:ℕ):GraphPoly K n:=
  (spectralMatrix K n d ρ).charpoly.coeff j

def spectralFamily (n:ℕ):Set (GraphPoly K n):=
  {p|p=edgePoly K n 1 ∨ ∃ (d:ℕ) (ρ:SpectralRep K n d) (j:ℕ),j<d∧p=spectralCoeff K n d ρ j}

def spectralAlgebra (n:ℕ):Subalgebra K (GraphPoly K n):=Algebra.adjoin K (spectralFamily K n)

def IsSpectralParameterSystem (n:ℕ):Prop:=
  ∃ S:Finset (GraphPoly K n),∀p:GraphPoly K n,
    IsGraphInvariant K n p↔p∈Submodule.span (spectralAlgebra K n) (S:Set (GraphPoly K n))

variable {K} {F:Type*}[hF:Field F][hAlg:Algebra K F]

def extensionRep {n d:ℕ}(ρ:SpectralRep K n d):SpectralRep F n d:=
  (algebraMap K F).mapMatrix.toMonoidHom.comp ρ

theorem spectralMatrix_evalLine {n d:ℕ}(ρ:SpectralRep K n d) (x:Edge (Fin n)→F):
    (spectralMatrix K n d ρ).map (evalLine (K:=K) x).toRingHom =
      (Polynomial.X:Polynomial F) • (weightedMatrix x (extensionRep (F:=F) ρ)).map Polynomial.C :=by
  apply Matrix.ext
  intro i j
  simp only [spectralMatrix,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,
     smul_eq_mul,map_sum,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_C]
  have he (e:Edge (Fin n)): (evalLine (K:=K) x) (MvPolynomial.C (ρ (edgeSwap e) i j)) =
    Polynomial.C (algebraMap K F (ρ (edgeSwap e) i j)) :=by
    rw [←MvPolynomial.algebraMap_eq,AlgHom.commutes]
    rfl
  simp only [he,weightedMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum,map_mul,
    Finset.mul_sum,extensionRep,MonoidHom.comp_apply,RingHom.toMonoidHom_eq_coe,
    RingHom.mapMatrix_apply,Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro e _
  change (evalLine (K:=K) x) (MvPolynomial.X e) * (evalLine (K:=K) x) (MvPolynomial.C (ρ (edgeSwap e) i j)) = _
  rw [he]
  unfold evalLine
  rw [MvPolynomial.aeval_X]
  change C (x e) * X * C (algebraMap K F (ρ (edgeSwap e) i j)) = X * (C (x e) * C (algebraMap K F (ρ (edgeSwap e) i j)))
  ring

theorem spectralCoeff_eval_zero {n d:ℕ}(ρ:SpectralRep K n d)
    (x:Edge (Fin n)→F) (hs:(weightedMatrix x (extensionRep (F:=F) ρ))^2=0)
    (j:ℕ) (hj:j<d):
    evalLine (K:=K) x (spectralCoeff K n d ρ j)=0:=by
  have hnil:IsNilpotent ((spectralMatrix K n d ρ).map (evalLine (K:=K) x).toRingHom):=by
    rw [spectralMatrix_evalLine]
    refine ⟨2,?_⟩
    rw [smul_pow,←Matrix.map_pow,hs]
    simp
  have hcp:((spectralMatrix K n d ρ).map (evalLine (K:=K) x).toRingHom).charpoly=
      Polynomial.X^d:=by
    have h:=Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil
    have h' := sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp h)
    simpa using h'
  rw [Matrix.charpoly_map] at hcp
  have hc:=congrArg (fun p:Polynomial (Polynomial F)=>p.coeff j) hcp
  rw [Polynomial.coeff_map,Polynomial.coeff_X_pow] at hc
  simpa [spectralCoeff,Nat.ne_of_lt hj] using hc

end
end ShapiroNullcone
