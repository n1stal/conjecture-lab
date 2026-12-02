module
public import NPGenericData
public import NPBlockRankGeneral
@[expose] public section
namespace PureMulti
open Finset Matrix Classical

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem npGenAdj_cert : ∀ i j k:Fin 9, i<j→j<k→¬npBad {i,j,k}→∀a b:Fin 6,
    ipTrim (ipDot (npGenAdj i j k a) (fun c=>npGenTriplePoly i j k c b)) =
      if a=b then ipTrim (npGenDet i j k) else [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem npGenBad_cert : ∀ i j k:Fin 9, i<j→j<k→npBad {i,j,k}→∀a b:Fin 6,
    ipTrim (ipDot (npGenBadLeft i j k a) (fun c=>npGenBadRight i j k c b)) = ipTrim (npGenTriplePoly i j k a b) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem npGenCoeff_cert : ∀ i j k:Fin 9, i<j→j<k→¬npBad {i,j,k}→
    let p:=npGenDet i j k
    p[p.length-1]?.getD 0=1 ∨ p[p.length-1]?.getD 0= -1 := by
  decide +kernel

noncomputable section
variable {K:Type*}[Field K]

theorem npGenAdj_eq (x:K)(i j k:Fin 9)(hi:i<j)(hj:j<k)(h:¬npBad {i,j,k}):
    (Matrix.of (fun a b=>ipEval x (npGenAdj i j k a b))) * npGenericTriple x i j k =
      (ipEval x (npGenDet i j k)) • (1:Matrix (Fin 6) (Fin 6) K) := by
  ext a b
  simp only [Matrix.mul_apply,Matrix.of_apply,npGenericTriple,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  have hc:=npGenAdj_cert i j k hi hj h a b
  by_cases hab:a=b
  · subst b
    rw [ite_eq_left rfl] at hc
    rw [ipDot_eq x _ _ _ hc]
    simp
  · rw [ite_eq_right hab] at hc
    have hh : ipTrim (ipDot (npGenAdj i j k a) (fun c=>npGenTriplePoly i j k c b))=ipTrim ([]:List ℤ):=hc
    rw [ipDot_eq x _ _ _ hh]
    simp [hab,ipEval]

theorem npGenBad_eq (x:K)(i j k:Fin 9)(hi:i<j)(hj:j<k)(h:npBad {i,j,k}):
    (Matrix.of (fun a c=>ipEval x (npGenBadLeft i j k a c))) * (Matrix.of (fun c b=>ipEval x (npGenBadRight i j k c b))) =
      npGenericTriple x i j k := by
  ext a b
  simp only [Matrix.mul_apply,Matrix.of_apply,npGenericTriple]
  exact ipDot_eq x _ _ _ (npGenBad_cert i j k hi hj h a b)

theorem npGenTriple_good (x:K)(i j k:Fin 9)(hi:i<j)(hj:j<k)(h:¬npBad {i,j,k})
    (hd:ipEval x (npGenDet i j k)≠0):
    (blockTriple (npGeneric x) i j k).rank=6 := by
  change (npGenericTriple x i j k).rank=6
  apply le_antisymm (Matrix.rank_le_width _)
  have hle:=Matrix.rank_mul_le_right (Matrix.of (fun a b=>ipEval x (npGenAdj i j k a b))) (npGenericTriple x i j k)
  rw [npGenAdj_eq x i j k hi hj h,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hd),Matrix.rank_one] at hle
  simpa using hle

theorem npGenTriple_bad (x:K)(i j k:Fin 9)(hi:i<j)(hj:j<k)(h:npBad {i,j,k}):
    (blockTriple (npGeneric x) i j k).rank≤4 := by
  change (npGenericTriple x i j k).rank≤4
  rw [←npGenBad_eq x i j k hi hj h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

#print axioms npGenTriple_good
#print axioms npGenTriple_bad
end
end PureMulti
