module
public import SpectralInvariant
@[expose] public section
namespace ShapiroNullcone
open Equiv Matrix Polynomial ThieryHSOP ThieryField
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K F:Type*}[hK:Field K][hF:Field F][hAlg:Algebra K F]

theorem spectralLine_constant {n:ℕ}(x:Edge (Fin n)→F)
    (h1:ThieryField.edgePower x 1=0)
    (hAll:∀d (ρ:SpectralRep K n d),(weightedMatrix x (extensionRep (F:=F) ρ))^2=0)
    {p:GraphPoly K n}(hp:p∈spectralAlgebra K n):
    ∃c:F,evalLine (K:=K) x p=Polynomial.C c:=by
  unfold spectralAlgebra at hp
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    rcases hp with h|⟨d,ρ,j,hj,h⟩
    · exact ⟨0,by rw [h,evalLine_edgePoly,h1];simp⟩
    · exact ⟨0,by rw [h,spectralCoeff_eval_zero ρ x (hAll d ρ) j hj];simp⟩
  | algebraMap c =>
    exact ⟨algebraMap K F c,by rw [AlgHom.commutes];rfl⟩
  | add p q hp hq ihp ihq =>
    obtain ⟨a,ha⟩:=ihp
    obtain ⟨b,hb⟩:=ihq
    exact ⟨a+b,by rw [map_add,ha,hb,map_add]⟩
  | mul p q hp hq ihp ihq =>
    obtain ⟨a,ha⟩:=ihp
    obtain ⟨b,hb⟩:=ihq
    exact ⟨a*b,by rw [map_mul,ha,hb,map_mul]⟩

def spectralLineConstantHom {n:ℕ}(x:Edge (Fin n)→F):
    spectralAlgebra K n→+*F :=
  Polynomial.constantCoeff.comp ((evalLine (K:=K) x).toRingHom.comp (spectralAlgebra K n).val.toRingHom)

theorem spectralLine_compat {n:ℕ}(x:Edge (Fin n)→F)
    (h1:ThieryField.edgePower x 1=0)
    (hAll:∀d (ρ:SpectralRep K n d),(weightedMatrix x (extensionRep (F:=F) ρ))^2=0):
    (algebraMap F (Polynomial F)).comp (spectralLineConstantHom (K:=K) x) =
    (evalLine (K:=K) x).toRingHom.comp (algebraMap (spectralAlgebra K n) (GraphPoly K n)):=by
  apply RingHom.ext
  intro a
  obtain ⟨c,hc⟩:=spectralLine_constant (K:=K) x h1 hAll a.property
  change Polynomial.C ((evalLine (K:=K) x (a:GraphPoly K n)).coeff 0) = evalLine (K:=K) x (a:GraphPoly K n)
  simp [hc]

theorem spectral_not_integral {n:ℕ}(x:Edge (Fin n)→F)
    (h1:ThieryField.edgePower x 1=0)
    (hAll:∀d (ρ:SpectralRep K n d),(weightedMatrix x (extensionRep (F:=F) ρ))^2=0)
    (p:GraphPoly K n) (hdeg:0<(evalLine (K:=K) x p).natDegree):
    ¬IsIntegral (spectralAlgebra K n) p:=by
  rintro ⟨q,hq,hqeval⟩
  have hm:=Polynomial.map_aeval_eq_aeval_map (spectralLine_compat (K:=K) x h1 hAll) q p
  change Polynomial.aeval p q=0 at hqeval
  rw [hqeval,map_zero] at hm
  have hf:(q.map (spectralLineConstantHom (K:=K) x)).comp (evalLine (K:=K) x p)=0:=by
    rw [Polynomial.comp_eq_aeval]
    exact hm.symm
  rcases Polynomial.comp_eq_zero_iff.mp hf with hz|⟨_,hc⟩
  · exact (hq.map (spectralLineConstantHom (K:=K) x)).ne_zero hz
  · rw [hc,Polynomial.natDegree_C] at hdeg
    omega

end
end ShapiroNullcone
