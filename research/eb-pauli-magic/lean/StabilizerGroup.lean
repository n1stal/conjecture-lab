import Walsh
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.GroupTheory.Coset.Card

/-! Actual signed seven-qubit Pauli stabilizer groups, and their rank-one
group-averaging projector.  This module is independent of the EB construction. -/
namespace EBMagic
open scoped BigOperators Matrix
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

abbrev StabMat := Matrix G G ℂ
abbrev StabKet := G → ℂ
abbrev StabLabels := G × G

noncomputable local instance (L : AddSubgroup StabLabels) : Fintype L := Fintype.ofFinite L

/-- Tensor products of X and Z in the computational basis of F₂⁷,
before multiplying by one of the four actual Pauli phases. -/
noncomputable def stabRaw (x z:G) : StabMat :=
  fun i j => if i=j+x then (ch z j:ℂ) else 0

noncomputable def stabPhased {L:AddSubgroup StabLabels} (phase:L→ℂ) (a:L) : StabMat :=
  phase a • stabRaw a.val.1 a.val.2

/-- A standard signed stabilizer subgroup, written by its Pauli labels.
The additive label group has exactly 2^7 elements. The explicit matrix
law asserts the actual signed Pauli operators form a group; Hermiticity
makes them signed Hermitian Paulis. The unique label zero is +I, so
the subgroup does not contain -I. -/
structure SignedPauliGroup where
  labels : AddSubgroup StabLabels
  card_labels : Nat.card labels = 128
  phase : labels → ℂ
  phase_cases : ∀ a, phase a = 1 ∨ phase a = -1 ∨
    phase a = Complex.I ∨ phase a = -Complex.I
  phase_zero : phase 0 = 1
  mul_law : ∀ a b, stabPhased phase (a+b) = stabPhased phase a * stabPhased phase b
  herm : ∀ a, (stabPhased phase a)ᴴ = stabPhased phase a

noncomputable def SignedPauliGroup.op (H:SignedPauliGroup) (a:H.labels) : StabMat :=
  stabPhased H.phase a

/-- A normalized vector in the common +1 eigenspace of a full-size
signed commuting Pauli group: the standard definition of a pure stabilizer. -/
def IsStabilizerKet (s:StabKet) : Prop :=
  (∑ i:G, Complex.normSq (s i)) = 1 ∧
    ∃ H : SignedPauliGroup, ∀ a:H.labels, (H.op a).mulVec s = s

lemma stab_card (H:SignedPauliGroup) : Fintype.card H.labels=128 := by
  rw [←Nat.card_eq_fintype_card,H.card_labels]

lemma stab_chC_sum (z:G) :
    (∑ i:G,(ch z i:ℂ)) = if z=0 then (128:ℂ) else 0 := by
  rw [←Complex.ofReal_sum,sum_ch_right]
  split <;> simp

lemma stabRaw_trace (x z:G) :
    Matrix.trace (stabRaw x z) = if x=0 ∧ z=0 then (128:ℂ) else 0 := by
  classical
  unfold Matrix.trace Matrix.diag
  by_cases hx:x=0
  · subst x
    simp only [stabRaw,add_zero,true_and]; simp
    exact stab_chC_sum z
  · have h (i:G) : i≠i+x := by
      intro hi
      apply hx
      exact add_left_cancel (show i+x=i+0 by simpa using hi.symm)
    simp [stabRaw,h,hx]

lemma stab_zero (H:SignedPauliGroup) : H.op 0 = 1 := by
  ext i j
  simp [SignedPauliGroup.op,stabPhased,H.phase_zero,stabRaw,Matrix.one_apply]

lemma stab_op_trace (H:SignedPauliGroup) (a:H.labels) :
    Matrix.trace (H.op a) = if a=0 then (128:ℂ) else 0 := by
  classical
  by_cases ha:a=0
  · subst a
    rw [stab_zero]
    simp [card_G,d]
  · have hn: ¬(a.val.1=0 ∧ a.val.2=0) := by
      intro h
      apply ha
      apply Subtype.ext
      exact Prod.ext h.1 h.2
    simp [SignedPauliGroup.op,stabPhased,Matrix.trace_smul,stabRaw_trace,hn,ha]

noncomputable def SignedPauliGroup.average (H:SignedPauliGroup) : StabMat :=
  (1/128:ℂ) • ∑ a:H.labels, H.op a

lemma stab_op_average (H:SignedPauliGroup) (a:H.labels) :
    H.op a * H.average = H.average := by
  classical
  unfold SignedPauliGroup.average
  rw [Matrix.mul_smul,Finset.mul_sum]
  have h (b:H.labels): H.op a * H.op b = H.op (a+b) := (H.mul_law a b).symm
  simp_rw [h]
  exact congrArg ((1/128:ℂ) • ·) (Equiv.sum_comp (Equiv.addLeft a) H.op)

lemma stab_average_idem (H:SignedPauliGroup) : H.average * H.average = H.average := by
  classical
  calc
    H.average * H.average = ((1/128:ℂ) • ∑ a:H.labels,H.op a) * H.average := rfl
    _ = (1/128:ℂ) • (∑ a:H.labels,H.op a * H.average) := by rw [Matrix.smul_mul,Finset.sum_mul]
    _ = (1/128:ℂ) • (∑ _a:H.labels,H.average) := by simp_rw [stab_op_average]
    _ = H.average := by
      ext i j
      rw [Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Finset.sum_const,Finset.card_univ,stab_card,nsmul_eq_mul]
      ring

lemma stab_average_herm (H:SignedPauliGroup) : H.averageᴴ=H.average := by
  classical
  unfold SignedPauliGroup.average
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_sum]
  have h (a:H.labels):(H.op a)ᴴ=H.op a := H.herm a
  simp_rw [h]
  congr 1
  simp

lemma stab_average_trace (H:SignedPauliGroup) : Matrix.trace H.average=1 := by
  classical
  unfold SignedPauliGroup.average
  rw [Matrix.trace_smul,Matrix.trace_sum]
  simp_rw [stab_op_trace]
  simp [smul_eq_mul]

lemma stab_average_fixed (H:SignedPauliGroup) (s:StabKet)
    (fix:∀ a:H.labels,(H.op a).mulVec s=s) : H.average.mulVec s=s := by
  classical
  funext i
  change (∑ j:G,H.average i j*s j)=s i
  simp only [SignedPauliGroup.average,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  have h (a:H.labels) : (∑ j:G,H.op a i j*s j)=s i := congrFun (fix a) i
  calc
    (∑ j:G, ((1/128:ℂ)*∑ a:H.labels,H.op a i j)*s j)
        = ∑ j:G, (1/128:ℂ)*∑ a:H.labels,H.op a i j*s j := by
            apply Finset.sum_congr rfl; intro j _
            rw [mul_assoc,Finset.sum_mul]
    _ = (1/128:ℂ)*∑ a:H.labels,∑ j:G,H.op a i j*s j := by
            rw [←Finset.mul_sum,Finset.sum_comm]
    _ = s i := by simp_rw [h]; simp [stab_card,nsmul_eq_mul]

noncomputable def stabPure (s:StabKet):StabMat := fun i j=>s i*star (s j)

lemma stab_pure_herm (s:StabKet) : (stabPure s)ᴴ=stabPure s := by
  ext i j
  simp [Matrix.conjTranspose_apply,stabPure,star_mul,mul_comm]

lemma stab_pure_trace (s:StabKet) (hn:∑ i:G,Complex.normSq (s i)=1) :
    Matrix.trace (stabPure s)=1 := by
  unfold Matrix.trace Matrix.diag stabPure
  simp_rw [show ∀ z:ℂ,z*star z=(Complex.normSq z:ℂ) from Complex.mul_conj]
  rw [←Complex.ofReal_sum,hn]
  simp

lemma stab_pure_idem (s:StabKet) (hn:∑ i:G,Complex.normSq (s i)=1) :
    stabPure s * stabPure s = stabPure s := by
  ext i j
  rw [Matrix.mul_apply]
  have h (k:G) : stabPure s i k * stabPure s k j =
      s i * (Complex.normSq (s k):ℂ) * star (s j) := by
    unfold stabPure
    calc
      _ = s i * (s k * star (s k)) * star (s j) := by ring
      _ = _ := by rw [show s k * star (s k) = (Complex.normSq (s k):ℂ) from Complex.mul_conj (s k)]
  simp_rw [h]
  rw [←Finset.sum_mul,←Finset.mul_sum,←Complex.ofReal_sum,hn]
  simp [stabPure]

lemma stab_left_pure (H:SignedPauliGroup) (s:StabKet)
    (fix:∀ a:H.labels,(H.op a).mulVec s=s) :
    H.average * stabPure s = stabPure s := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [stabPure,←mul_assoc]
  rw [←Finset.sum_mul]
  have h : (∑ k:G,H.average i k*s k)=s i := congrFun (stab_average_fixed H s fix) i
  rw [h]

lemma stab_right_pure (H:SignedPauliGroup) (s:StabKet)
    (fix:∀ a:H.labels,(H.op a).mulVec s=s) :
    stabPure s * H.average = stabPure s := by
  have h:=congrArg Matrix.conjTranspose (stab_left_pure H s fix)
  simpa only [Matrix.conjTranspose_mul,stab_pure_herm,stab_average_herm] using h

/-- An idempotent Hermitian matrix of trace zero is zero. This proof uses
only the sum of squared moduli of its entries, not a spectral assumption. -/
lemma stab_herm_idem_zero (A:StabMat) (ha:Aᴴ=A) (hi:A*A=A)
    (ht:Matrix.trace A=0) : A=0 := by
  classical
  have hstar (i j:G): A j i=star (A i j) := by
    have h:=congrArg (fun M:StabMat=>M j i) ha
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hdiag (i:G): A i i = (↑(∑ j:G,Complex.normSq (A i j)):ℂ) := by
    have h:=congrArg (fun M:StabMat=>M i i) hi
    change (A*A) i i=A i i at h
    calc
      A i i = (A*A) i i := h.symm
      _ = _ := by
        rw [Matrix.mul_apply]
        simp_rw [hstar i,show ∀ z:ℂ,z*star z=(Complex.normSq z:ℂ) from Complex.mul_conj]
        exact (Complex.ofReal_sum _ _).symm
  have hsum:(∑ i:G,∑ j:G,Complex.normSq (A i j))=0 := by
    have h:=ht
    unfold Matrix.trace Matrix.diag at h
    simp_rw [hdiag,←Complex.ofReal_sum] at h
    exact_mod_cast h
  have hall:∀ i ∈ (Finset.univ:Finset G),(∑ j:G,Complex.normSq (A i j))=0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _=>Finset.sum_nonneg fun j _=>Complex.normSq_nonneg _)).mp hsum
  ext i j
  have hh:=hall i (Finset.mem_univ i)
  have h0:Complex.normSq (A i j)=0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _=>Complex.normSq_nonneg _)).mp hh j (Finset.mem_univ j)
  simpa using Complex.normSq_eq_zero.mp h0

/-- Actual group average is the pure state's density matrix. This derives
the projector formula from normalization and the standard common fixed
vector definition; it is not a defining assumption about stabilizers. -/
theorem stab_average_pure (H:SignedPauliGroup) (s:StabKet)
    (hn:∑ i:G,Complex.normSq (s i)=1)
    (fix:∀ a:H.labels,(H.op a).mulVec s=s) :
    H.average=stabPure s := by
  have hherm:(H.average-stabPure s)ᴴ=H.average-stabPure s := by
    rw [Matrix.conjTranspose_sub,stab_average_herm,stab_pure_herm]
  have hmul:(H.average-stabPure s)*(H.average-stabPure s)=H.average-stabPure s := by
    rw [sub_mul,mul_sub,mul_sub,stab_average_idem,stab_left_pure H s fix,
      stab_right_pure H s fix,stab_pure_idem s hn,sub_self,sub_zero]
  have htr:Matrix.trace (H.average-stabPure s)=0 := by
    rw [Matrix.trace_sub,stab_average_trace,stab_pure_trace s hn,sub_self]
  exact sub_eq_zero.mp (stab_herm_idem_zero _ hherm hmul htr)

#print axioms stab_average_pure
end EBMagic
