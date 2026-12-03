import SingletonGeneral
import AlignmentAttainment
open Matrix Finset Filter Set
open scoped BigOperators ComplexConjugate ComplexOrder Topology Kronecker
namespace SpinEntropy
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000
variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]

/-- For every actual complex qubit density the proven lower bound is attained,
by local rotations of common product top-eigenvector retained programs. -/
theorem singleton_general_attained (p : Fin n→ℝ) (Q : Q2) (r : ℝ) (s₀ : s)
    (hp : ∀i,0≤p i) (hp1 : ∑i,p i=1) (hQ : Q.PosSemidef) (hQ1 : rt Q=1)
    (hr : 0≤r) (hr1 : r≤1) :
    let a := canonical hQ.isHermitian
    let q := min (a.val false) (a.val true)
    ∃ (τ : RetStates n s) (σ : Sq (Phys n s))
      (hτ : ∀i,(τ i).PosSemidef) (_ht : ∀i,rt (τ i)=1)
      (hσ : σ.PosSemidef) (_hσ1 : rt σ=1),
      S (genericSingleton_psd p Q r τ σ hp hQ hr hr1 hτ hσ).isHermitian =
      binaryEntropy (r*q)+(r*q)*shannon p := by
  let a := canonical hQ.isHermitian
  let q := min (a.val false) (a.val true)
  have hchoice : 0≤q ∧ q≤1/2 ∧ ∃ U : Q2,qubitUnitary U ∧ Q=U*biasedNoise q*Uᴴ :=
    noise_eigenbasis Q hQ hQ1
  obtain ⟨hq,hq1,U,hU,hQeq⟩ := hchoice
  let P : Fin n→Q2 := fun _=>U
  let V : Sq (Phys n s) := tensorU P
  let R (i : Fin n) : Sq (RestBits i×s) := tensorU (fun j:RestIndex i=>P j.val)
  have hVL : Vᴴ*V=1 := tensorU_left P (fun _=>hU)
  have hVR : V*Vᴴ=1 := tensorU_right P (fun _=>hU)
  have hRL (i : Fin n) : (R i)ᴴ*R i=1 := tensorU_left _ (fun _=>hU)
  let τ (i : Fin n) := R i*alignedRet s₀ i*(R i)ᴴ
  let σ := V*alignedEmpty s₀*Vᴴ
  have hτ (i : Fin n) : (τ i).PosSemidef :=
    (alignedRet_psd s₀ i).mul_mul_conjTranspose_same (R i)
  have ht (i : Fin n) : rt (τ i)=1 := by
    unfold τ
    rw [rt_conj _ (hRL i),alignedRet_trace]
  have hσ : σ.PosSemidef := (alignedEmpty_psd s₀).mul_mul_conjTranspose_same V
  have hσ1 : rt σ=1 := by unfold σ;rw [rt_conj _ hVL,alignedEmpty_trace]
  have hτback (i : Fin n) : (R i)ᴴ*τ i*R i=alignedRet s₀ i := by
    unfold τ
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hRL,one_mul,Matrix.mul_assoc,hRL,mul_one]
  have hσback : Vᴴ*σ*V=alignedEmpty s₀ := by
    unfold σ
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hVL,one_mul,Matrix.mul_assoc,hVL,mul_one]
  have hQback : Uᴴ*Q*U=biasedNoise q := by
    rw [hQeq,← Matrix.mul_assoc,← Matrix.mul_assoc,hU.1,one_mul,Matrix.mul_assoc,hU.1,mul_one]
  have hCov (i : Fin n) : Vᴴ*liftPort i Q (τ i)*V=
      liftPort i (biasedNoise q) (alignedRet s₀ i) := by
    unfold V
    rw [tensorU_covariant]
    change liftPort i (Uᴴ*Q*U) ((R i)ᴴ*τ i*R i)=_
    rw [hQback,hτback]
  let H := genericSingletonDensity p Q r τ σ
  let hH := genericSingleton_psd p Q r τ σ hp hQ hr hr1 hτ hσ
  let hH' := hH.conjTranspose_mul_mul_same V
  have hEq : Vᴴ*H*V=biasedSingletonDensity p q r (alignedRet s₀) (alignedEmpty s₀) := by
    unfold H genericSingletonDensity biasedSingletonDensity
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,
      Matrix.sum_mul,hCov,hσback]
  have hInv : S hH'.isHermitian=S hH.isHermitian := by
    let hH'' := hH.mul_mul_conjTranspose_same Vᴴ
    have he : S hH'.isHermitian=S hH''.isHermitian :=
      S_congr (by rw [Matrix.conjTranspose_conjTranspose]) _ _
    rw [he]
    exact S_unitary hH.isHermitian Vᴴ
      (by rw [Matrix.conjTranspose_conjTranspose,hVR])
      (by rw [Matrix.conjTranspose_conjTranspose,hVL]) hH''.isHermitian
  let hBi := biasedSingleton_psd p q r (alignedRet s₀) (alignedEmpty s₀)
    hp hp1 hq hq1 hr hr1 (alignedRet_psd s₀) (alignedRet_trace s₀)
    (alignedEmpty_psd s₀) (alignedEmpty_trace s₀)
  refine ⟨τ,σ,hτ,ht,hσ,hσ1,?_⟩
  change S hH.isHermitian= binaryEntropy (r*q)+(r*q)*shannon p
  calc
    S hH.isHermitian=S hH'.isHermitian := hInv.symm
    _=S hBi.isHermitian := S_congr hEq _ _
    _=_ := singleton_biased_attained p q r s₀ hp hp1 hq hq1 hr hr1

#print axioms singleton_general_attained
end
end SpinEntropy
