module
public import FMPLinearCofactor
@[expose] public section
namespace FMPPolyExterior
open Polynomial FMPExterior FMPPolyRing
noncomputable section

theorem mixedContinuation_single {m:ℕ} (fixed:List (PolyVec (m+1))) (f:PolyVec (m+1))
    (hlen:fixed.length=m) (hf:∀ b∈fixed,evalVec b 0 0=0) :
    (mixedContinuation fixed [] f 1).coeff 1 =
      (-1:ℚ)^fixed.length * (FMPAlgebra.linSum (f 0)*lowerDet (fixed.map (fun b=>evalVec b 0))) := by
  let B := fixed.map (fun b=>evalVec b 0)
  have hB:∀ b∈B,b 0=0:=by intro b hb; obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hb; exact hf c hc
  have hl:B.length+([]:List (Vec (m+1))).length=m:=by simpa [B] using hlen
  have hbase:∀ b∈([]:List (Vec (m+1))),b 0=0:=by simp
  have htail:(tailMixPoly ([]:List (Vec (m+1))) f 1).coeff 1=(sumVec f).coeff 1:=by
    unfold tailMixPoly
    rw [Polynomial.finsetSum_coeff,Finset.sum_range_succ,Finset.sum_range_succ]
    simp [Polynomial.coeff_mul_C,tailPoly_linear _ _ _ (sumVec_zero f) (pairVec_zero f),orderedCoeff]
  unfold mixedContinuation
  rw [project_coeff,Polynomial.mul_coeff_one,fixedWedge_zero,
    tailMix_zero _ _ _ (by simp),mul_zero,add_zero,htail,sumVec_linear]
  have he : (fixed.map (fun b=>wedge (evalVec b 0))).prod=wedgeProd B:=by simp [B,wedgeProd,List.map_map,Function.comp_def]
  rw [he]
  change detLift (m+1) (wedgeProd B*wedge (fun i=>FMPAlgebra.linSum (f i)))=_
  have hs:=Sfun_formula B [] (fun i=>FMPAlgebra.linSum (f i)) hl hB hbase
  rw [Sfun_apply] at hs
  simp [wedgeProd] at hs
  simpa [B,wedgeProd,mul_assoc] using hs

#print axioms mixedContinuation_single
end
end FMPPolyExterior
