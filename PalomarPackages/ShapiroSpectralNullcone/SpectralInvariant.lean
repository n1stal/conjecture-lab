module
public import SpectralModel
@[expose] public section
namespace ShapiroNullcone
open Equiv Matrix Polynomial ThieryHSOP ThieryField
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {V:Type*}[hD:DecidableEq V]
theorem edgeSwap_relabel (σ:Equiv.Perm V)(e:Edge V):
    σ*edgeSwap e=edgeSwap (edgeRelabel σ e)*σ:=by
  obtain ⟨s,hs⟩:=e
  induction s using Sym2.inductionOn with
  | _ a b =>
    change σ*Equiv.swap a b=Equiv.swap (σ a) (σ b)*σ
    exact Equiv.mul_swap_eq_swap_mul σ a b

variable {K:Type*}[hK:Field K]
def symbolicRep {n d:ℕ}(ρ:SpectralRep K n d):
    Equiv.Perm (Fin n)→*Matrix (Fin d) (Fin d) (GraphPoly K n):=
  (MvPolynomial.C : K→+*GraphPoly K n).mapMatrix.toMonoidHom.comp ρ

theorem spectralMatrix_symbolic {n d:ℕ}(ρ:SpectralRep K n d):
    spectralMatrix K n d ρ=∑ e:Edge (Fin n),(MvPolynomial.X e:GraphPoly K n)•symbolicRep ρ (edgeSwap e):=rfl

theorem spectralMatrix_rename {n d:ℕ}(ρ:SpectralRep K n d)(σ:Equiv.Perm (Fin n)):
    (spectralMatrix K n d ρ).map (MvPolynomial.rename (edgeRelabel σ)).toRingHom =
      symbolicRep ρ σ⁻¹ * spectralMatrix K n d ρ * symbolicRep ρ σ:=by
  have hm:(spectralMatrix K n d ρ).map (MvPolynomial.rename (edgeRelabel σ)).toRingHom=
      ∑ e:Edge (Fin n),(MvPolynomial.X (edgeRelabel σ e):GraphPoly K n)•symbolicRep ρ (edgeSwap e):=by
    apply Matrix.ext
    intro i j
    simp only [spectralMatrix,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,map_sum,map_mul,MvPolynomial.rename_X,MvPolynomial.rename_C,
      symbolicRep,MonoidHom.comp_apply,RingHom.toMonoidHom_eq_coe,RingHom.mapMatrix_apply]
    apply Finset.sum_congr rfl
    intro e _
    change MvPolynomial.rename (edgeRelabel σ) (MvPolynomial.X e) * MvPolynomial.rename (edgeRelabel σ) (MvPolynomial.C (ρ (edgeSwap e) i j)) = MvPolynomial.X (edgeRelabel σ e) * MvPolynomial.C (ρ (edgeSwap e) i j)
    simp
  rw [hm,spectralMatrix_symbolic,Matrix.mul_sum,Matrix.sum_mul]
  apply Fintype.sum_equiv (edgeRelabel σ)
  intro e
  rw [mul_smul_comm,smul_mul_assoc]
  congr 1
  rw [←map_mul,←map_mul]
  have he:=edgeSwap_relabel σ e
  apply congrArg (symbolicRep ρ)
  symm
  calc _ = σ⁻¹*(σ*edgeSwap e) := by rw [mul_assoc,←he]
       _ = edgeSwap e := by simp [←mul_assoc]

theorem spectralCoeff_invariant {n d:ℕ}(ρ:SpectralRep K n d)(j:ℕ):
    IsGraphInvariant K n (spectralCoeff K n d ρ j):=by
  intro σ
  have hc:((spectralMatrix K n d ρ).map (MvPolynomial.rename (edgeRelabel σ)).toRingHom).charpoly=
      (spectralMatrix K n d ρ).charpoly:=by
    rw [spectralMatrix_rename,Matrix.charpoly_mul_comm]
    rw [←mul_assoc,←map_mul,mul_inv_cancel, map_one,one_mul]
  rw [Matrix.charpoly_map] at hc
  have hh:=congrArg (fun p:Polynomial (GraphPoly K n)=>p.coeff j) hc
  simpa [spectralCoeff,Polynomial.coeff_map] using hh

theorem spectralAlgebra_invariant (n:ℕ){p:GraphPoly K n}
    (hp:p∈spectralAlgebra K n):IsGraphInvariant K n p:=by
  unfold spectralAlgebra at hp
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    rcases hp with h|⟨d,ρ,j,hj,h⟩
    · rw [h];exact edgePoly_invariant K n 1
    · rw [h];exact spectralCoeff_invariant ρ j
  | algebraMap c =>
    intro σ
    exact AlgHom.commutes _ c
  | add p q hp hq ihp ihq =>
    exact invariant_add K n ihp ihq
  | mul p q hp hq ihp ihq =>
    exact invariant_mul K n ihp ihq

noncomputable def invariantsOverSpectra (n:ℕ):Subalgebra (spectralAlgebra K n) (GraphPoly K n) where
  carrier:={p|IsGraphInvariant K n p}
  mul_mem':=invariant_mul K n
  add_mem':=invariant_add K n
  algebraMap_mem':=fun p=>spectralAlgebra_invariant n p.property

theorem spectralParameter_iff_FG (n:ℕ):
    IsSpectralParameterSystem K n↔(invariantsOverSpectra (K:=K) n).toSubmodule.FG:=by
  constructor
  · rintro ⟨S,h⟩
    refine ⟨S,?_⟩
    ext p
    exact (h p).symm
  · rintro ⟨S,h⟩
    refine ⟨S,fun p=>?_⟩
    change p∈(invariantsOverSpectra (K:=K) n).toSubmodule↔_
    rw [h]

end
end ShapiroNullcone
