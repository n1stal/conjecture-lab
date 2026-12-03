module
public import ClarisseSpectrum

@[expose] public section
open Finset Matrix Complex PPTBoundary QubitCollar SchmidtTwo SchmidtK
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker
namespace ClarisseK2
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1200000

variable {A:Type*}[Fintype A][DecidableEq A]

def inclusionMatrix (e:Fin 4↪A):Matrix A (Fin 4) ℂ:=
  fun i j=>if i=e j then 1 else 0

theorem inclusion_isometry (e:Fin 4↪A):
    (inclusionMatrix e)ᴴ*inclusionMatrix e=1:=by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,inclusionMatrix,Complex.star_def]
  rw [sum_eq_single (e i)]
  · by_cases h:i=j
    · subst j;simp [Matrix.one_apply]
    · have he:e i≠e j:=fun h'=>h (e.injective h')
      simp [Matrix.one_apply,h,he]
  · intro k _ hk
    simp [hk]
  · simp

variable {B:Type*}[Fintype B][DecidableEq B]

/-- Every physical system with at least four local levels in both factors
has exactly the extremal positive white-noise coefficient fourteen,
not merely a dimension-free infimum attained in one special dimension. -/
theorem clarisse_sharpness_each_dim (hA:4≤Fintype.card A)(hB:4≤Fintype.card B):
    ∃rho:Mat A B,rho.PosSemidef∧rho.trace=1∧
      ∀beta:ℝ,14<beta→¬schmidtK 2 ((1:Mat A B)+beta •rho):=by
  let eA:Fin 4↪A:=⟨fun i=>(Fintype.equivFin A).symm (Fin.castLEEmb hA i),
    fun i j he=>(Fin.castLEEmb hA).injective ((Fintype.equivFin A).symm.injective he)⟩
  let eB:Fin 4↪B:=⟨fun i=>(Fintype.equivFin B).symm (Fin.castLEEmb hB i),
    fun i j he=>(Fin.castLEEmb hB).injective ((Fintype.equivFin B).symm.injective he)⟩
  let L:=inclusionMatrix eA
  let R:=inclusionMatrix eB
  let M:=L⊗ₖR
  have hL:Lᴴ*L=1:=inclusion_isometry eA
  have hR:Rᴴ*R=1:=inclusion_isometry eB
  have hM:Mᴴ*M=1:=by
    dsimp [M]
    rw [conjTranspose_kronecker,←mul_kronecker_mul,hL,hR,Matrix.one_kronecker_one]
  let P:Mat (Fin 4) (Fin 4):=dyad maxEntFour maxEntFour
  have hP:P.PosSemidef:=Matrix.posSemidef_vecMulVec_self_star _
  have trP:P.trace=1:=by unfold P;rw [trace_dyad,linf_mass,maxEntFour_mass,Complex.ofReal_one]
  let rho:Mat A B:=M*P*Mᴴ
  have hr:rho.PosSemidef:=hP.mul_mul_conjTranspose_same M
  have ht:rho.trace=1:=by
    unfold rho
    rw [trace_mul_comm,←Matrix.mul_assoc,hM,Matrix.one_mul,trP]
  refine ⟨rho,hr,ht,?_⟩
  intro beta hb h
  have hh:=local_SN2 Lᴴ Rᴴ h
  have eq:(Lᴴ⊗ₖRᴴ)*((1:Mat A B)+beta •rho)*(Lᴴ⊗ₖRᴴ)ᴴ=
      (1:Mat (Fin 4) (Fin 4))+beta •P:=by
    rw [←conjTranspose_kronecker]
    change Mᴴ*((1:Mat A B)+beta •rho)*Mᴴᴴ=_
    rw [conjTranspose_conjTranspose,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,
      Matrix.mul_smul,Matrix.smul_mul,hM]
    have inner:Mᴴ*rho*M=P:=by
      unfold rho
      calc
        _=(Mᴴ*M)*P*(Mᴴ*M):=by simp [Matrix.mul_assoc]
        _=_:=by rw [hM,Matrix.one_mul,Matrix.mul_one]
    rw [inner]
  rw [eq] at hh
  exact sharp_fourteen beta hb hh

#print axioms clarisse_sharpness_each_dim
end
end ClarisseK2

