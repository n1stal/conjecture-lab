module
public import TypeRows
import Mathlib.Tactic.FieldSimp
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
namespace PlatypusPPT
namespace General
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000

variable {m N:ℕ}

/-- The pure orientation amplitudes in each type block are uniform
over the orientations of a fixed label word. Thus the positive
normalized row matrix accepts the actual postselected state exactly. -/
theorem typeMatrix_pair (y:Coeff m) (hy:∀i,0≤y i) (hy1:∀i,y i≤1)
    {q:Coeff m}(hq:probability q){a:ℝ}{b:Coeff m}(ha:0≤a) (hb:∀i,0≤b i) (hs:a+∑i:Fin m,b i=1)
    (t:CT m N):
    pairing (typeMatrix y t) (wordTensor (pairState q a b) N)=
      typeRowValue y t*typeMass t (wordTensor (pairState q a b) N):=by
  classical
  let X:=wordTensor (pairState q a b) N
  have hXD:=pairState_density hq ha hb hs
  have hterm (p r:WordPair m N):(typeMatrix y t p r*X r p).re=typeEntry y t p r*(X p p).re:=by
    by_cases ht:wordType p=t∧wordType r=t∧isCross p∧isCross r
    · obtain ⟨f,o,rfl⟩:=ht.2.2.1
      obtain ⟨g,v,rfl⟩:=ht.2.2.2
      unfold X
      by_cases h:f=g
      · subst g
        have hsame:sameType f o v:=(crossWord_sameType f o v).1 (ht.1.trans ht.2.1.symm)
        rw[pairTensor_cross,ite_eq_left rfl,pairTensor_diag_cross,←amplitudeWeight_same hsame,
          (typeEntry_exact y hy hy1 _ _ _).1,←Complex.ofReal_mul,Complex.ofReal_re,Complex.ofReal_re]
      · have hC:typeMatrix y t (crossWord f o) (crossWord g v)=0:=by
          unfold typeMatrix
          rw[typeProject_apply,ite_eq_left ⟨ht.1,ht.2.1⟩,witnessTensor_cross,ite_eq_right h]
        simp[typeEntry,hC]
    · have hC:=typeMatrix_off y hy hy1 t p r ht
      simp[typeEntry,hC]
  unfold X at hterm
  rw[pairing_entry_sum]
  simp_rw[hterm,←Finset.sum_mul,typeRow_exact y hy hy1]
  rw[typeMass_diag,Finset.mul_sum,sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases ht:wordType p=t
  · by_cases hp:isCross p
    · simp[ht,hp]
    · have h0:X p p=0:=wordTensor_nonCross (pairState_nonCross q a b) p p hp
      unfold X at h0
      simp only[ht,hp,and_false,ite_false,ite_true,h0,Complex.zero_re,mul_zero,zero_mul]
  · simp[ht]

theorem normType_pair (y:Coeff m) (hy:∀i,0≤y i) (hy1:∀i,y i≤1)
    {q:Coeff m}(hq:probability q){a:ℝ}{b:Coeff m}(ha:0≤a) (hb:∀i,0≤b i) (hs:a+∑i:Fin m,b i=1)
    (t:CT m N):
    pairing (normalizedTypeEffect y t) (wordTensor (pairState q a b) N)=
      typeMass t (wordTensor (pairState q a b) N):=by
  unfold normalizedTypeEffect
  rw[pairing_smul_left,typeMatrix_pair y hy hy1 hq ha hb hs]
  rw[←mul_assoc,div_mul_cancel₀ _ (by linarith[typeRowValue_ge_one y hy t]),one_mul]

/-- Actual finite-use PPT protocol with exact type-conditional acceptance.
Every good type may be harvested simultaneously. -/
theorem type_protocol_lower{q:Coeff m}(hq:probability q){a:ℝ}{b:Coeff m}
    (ha:0≤a) (hb:∀i,0≤b i) (hs:a+∑i:Fin m,b i=1) (y:Coeff m)
    (hy:∀i,0≤y i) (hy1:∀i,y i≤1) (hySq:∑i:Fin m,y i*y i=1)
    {K:ℕ}(hK:1<K) (S:Finset (CT m N)) (hS:∀t∈S,(K:ℝ)≤typeRowValue y t):
    ∃p:Protocol m (finWire K) (finWire K) N,
      pairing (phi K) (run (actual q) p)=
        ∑t∈S,typeMass t (wordTensor (pairState q a b) N):=by
  let E:=∑t∈S,normalizedTypeEffect y t
  have hE:=combine_type_effects S (normalizedTypeEffect y)
    (div_nonneg zero_le_one (Nat.cast_nonneg K))
    (fun t _=>normType_psd y hy hy1 t)
    (fun t ht=>by
      simpa only[Complex.ofReal_div,Complex.ofReal_one] using
        normType_pt y hy hySq t (by omega : 0<K) (hS t ht))
  let p:=wordIidProtocol q a b ha hb hs N
  refine ⟨.step p (distill K E) (distill_PPT hK hE.1 hE.2),?_⟩
  change pairing (phi K) (distill K E (run (actual q) p))=_
  rw[distill_fidelity hK,wordIidProtocol_run hq ha hb hs]
  unfold E
  rw[pairing_finset_left]
  exact sum_congr rfl fun t _=>normType_pair y hy hy1 hq ha hb hs t

#print axioms normType_pair
#print axioms type_protocol_lower
end
end General
end PlatypusPPT
