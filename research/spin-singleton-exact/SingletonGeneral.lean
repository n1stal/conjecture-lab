import SingletonBiased
import TensorUnitary
open Matrix Finset Filter Set
open scoped BigOperators ComplexConjugate ComplexOrder Topology Kronecker
namespace SpinEntropy
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000

def flipQ : Q2 := fun a b=>if a=(!b) then 1 else 0

lemma flipQ_unitary : qubitUnitary flipQ := by
  constructor <;> ext a b <;> cases a <;> cases b <;>
    simp [flipQ,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_bool,Matrix.one_apply]

lemma flipQ_noise (q : ℝ) :
    flipQ*biasedNoise q*flipQᴴ=rd (fun b : Bool=>if b then 1-q else q) := by
  ext a b
  cases a <;> cases b <;>
    simp [flipQ,biasedNoise,rd,Matrix.diagonal,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_bool]

/-- Every actual one-qubit density has the asserted low eigenvalue and an exact
unitary basis in which the two eigenvalues are (1-q,q) in that order. -/
theorem noise_eigenbasis (Q : Q2) (hQ : Q.PosSemidef) (htQ : rt Q=1) :
    let a := canonical hQ.isHermitian
    let q := min (a.val false) (a.val true)
    0≤q ∧ q≤1/2 ∧ ∃ U : Q2,qubitUnitary U ∧ Q=U*biasedNoise q*Uᴴ := by
  let a := canonical hQ.isHermitian
  let q := min (a.val false) (a.val true)
  have h0 : 0≤a.val false := canonical_nonneg hQ false
  have h1 : 0≤a.val true := canonical_nonneg hQ true
  have hs : a.val false+a.val true=1 := by
    have he := a.rt_eq
    rw [htQ,Fintype.sum_bool] at he
    linarith
  have hunit : qubitUnitary a.U := ⟨a.left,a.right⟩
  change 0≤q ∧ q≤1/2 ∧ _
  by_cases ht : a.val true≤a.val false
  · have hq : q=a.val true := min_eq_right ht
    have hd : biasedNoise q=rd a.val := by
      unfold biasedNoise
      congr 1
      funext b
      cases b
      · simp [hq]
        linarith
      · simp [hq]
    refine ⟨by rw [hq]; exact h1,by rw [hq];linarith, a.U,hunit,?_⟩
    rw [hd]
    exact a.eqn
  · have hf : a.val false≤a.val true := le_of_lt (lt_of_not_ge ht)
    have hq : q=a.val false := min_eq_left hf
    have hd : flipQ*biasedNoise q*flipQᴴ=rd a.val := by
      rw [flipQ_noise]
      congr 1
      funext b
      cases b
      · simp [hq]
      · simp [hq]
        linarith
    have hUU : qubitUnitary (a.U*flipQ) := by
      unfold qubitUnitary
      constructor
      · rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc a.Uᴴ,a.left,one_mul,flipQ_unitary.1]
      · rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc flipQ,flipQ_unitary.2,one_mul,a.right]
    refine ⟨by rw [hq];exact h0,by rw [hq];linarith,a.U*flipQ,hUU,?_⟩
    calc
      Q=a.U*rd a.val*a.Uᴴ := a.eqn
      _=a.U*(flipQ*biasedNoise q*flipQᴴ)*a.Uᴴ := by rw [hd]
      _=(a.U*flipQ)*biasedNoise q*(a.U*flipQ)ᴴ := by
        simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]

/-- The original arbitrary complex qubit-noise matrix in actual tensor coordinates. -/
def genericSingletonDensity (p : Fin n→ℝ) (Q : Q2) (r : ℝ) (τ : RetStates n s) (σ : Sq (Phys n s)) :
    Sq (Phys n s) :=
  r•(∑i,p i•liftPort i Q (τ i))+(1-r)•σ

lemma genericSingleton_psd (p : Fin n→ℝ) (Q : Q2) (r : ℝ) (τ : RetStates n s) (σ : Sq (Phys n s))
    (hp : ∀i,0≤p i) (hQ : Q.PosSemidef) (hr : 0≤r) (hr1 : r≤1)
    (hτ : ∀i,(τ i).PosSemidef) (hσ : σ.PosSemidef) :
    (genericSingletonDensity p Q r τ σ).PosSemidef :=
  ((Matrix.posSemidef_sum _ fun i _=>(liftPort_psd i Q (τ i) hQ (hτ i)).smul (hp i)).smul hr).add
    (hσ.smul (sub_nonneg.mpr hr1))

lemma S_unitary {k : Type*} [Fintype k] [DecidableEq k] {A : Sq k} (ha : A.IsHermitian)
    (U : Sq k) (hL : Uᴴ*U=1) (hR : U*Uᴴ=1) (hb : (U*A*Uᴴ).IsHermitian) :
    S hb=S ha := entropyQ_eq (canonical hb) ((canonical ha).unitConj U hL hR)

theorem in_eigenbasis_entropy (p : Fin n→ℝ) (Q : Q2) (q r : ℝ)
    (τ : RetStates n s) (σ : Sq (Phys n s)) (U : Q2)
    (hp : ∀i,0≤p i) (hp1 : ∑i,p i=1) (hq : 0≤q) (hq1 : q≤1/2)
    (hQ : Q.PosSemidef) (hU : qubitUnitary U) (he : Q=U*biasedNoise q*Uᴴ)
    (hr : 0≤r) (hr1 : r≤1) (hτ : ∀i,(τ i).PosSemidef) (ht : ∀i,rt (τ i)=1)
    (hσ : σ.PosSemidef) (hσ1 : rt σ=1) :
    binaryEntropy (r*q)+(r*q)*shannon p ≤
      S (genericSingleton_psd p Q r τ σ hp hQ hr hr1 hτ hσ).isHermitian := by
  let P : Fin n→Q2 := fun _=>U
  let V : Sq (Phys n s) := tensorU P
  let R (i : Fin n) : Sq (RestBits i×s) := tensorU (fun j : RestIndex i=>P j.val)
  let τ' (i : Fin n) := (R i)ᴴ*τ i*R i
  let σ' := Vᴴ*σ*V
  have hVL : Vᴴ*V=1 := tensorU_left P (fun _=>hU)
  have hVR : V*Vᴴ=1 := tensorU_right P (fun _=>hU)
  have hRR (i : Fin n) : R i*(R i)ᴴ=1 := tensorU_right _ (fun _=>hU)
  have hτ' (i : Fin n) : (τ' i).PosSemidef := (hτ i).conjTranspose_mul_mul_same (R i)
  have ht' (i : Fin n) : rt (τ' i)=1 := by
    unfold τ'
    rw [rt_mul_comm,← Matrix.mul_assoc,hRR,one_mul,ht]
  have hσ' : σ'.PosSemidef := hσ.conjTranspose_mul_mul_same V
  have hσ1' : rt σ'=1 := by
    unfold σ'
    rw [rt_mul_comm,← Matrix.mul_assoc,hVR,one_mul,hσ1]
  have hqE : Uᴴ*Q*U=biasedNoise q := by
    rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,hU.1,one_mul,Matrix.mul_assoc,hU.1,mul_one]
  have hc (i : Fin n) : Vᴴ*liftPort i Q (τ i)*V=liftPort i (biasedNoise q) (τ' i) := by
    unfold V
    rw [tensorU_covariant]
    change liftPort i (Uᴴ*Q*U) (τ' i)=_
    rw [hqE]
  let H := genericSingletonDensity p Q r τ σ
  have hH : H.PosSemidef := genericSingleton_psd p Q r τ σ hp hQ hr hr1 hτ hσ
  have hcH : Vᴴ*H*V=biasedSingletonDensity p q r τ' σ' := by
    unfold H genericSingletonDensity biasedSingletonDensity
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,hc]
    rfl
  have hb : (Vᴴ*H*V).PosSemidef := hH.conjTranspose_mul_mul_same V
  let hBi := biasedSingleton_psd p q r τ' σ' hp hp1 hq hq1 hr hr1 hτ' ht' hσ' hσ1'
  have hE : S hb.isHermitian=S hH.isHermitian := by
    let a := canonical hH.isHermitian
    let b := a.unitConj Vᴴ (by rw [Matrix.conjTranspose_conjTranspose,hVR])
      (by rw [Matrix.conjTranspose_conjTranspose,hVL])
    let b' := b.cast (by rw [Matrix.conjTranspose_conjTranspose] :
      Vᴴ*H*(Vᴴ)ᴴ=Vᴴ*H*V)
    calc S hb.isHermitian=entropyQ b' := entropyQ_eq _ _
         _=entropyQ a := by simp [entropyQ,b',b,QSpec.unitConj]
         _=S hH.isHermitian := rfl
  have hmain := singleton_biased p q r τ' σ' hp hp1 hq hq1 hr hr1 hτ' ht' hσ' hσ1'
  have heq := S_congr hcH.symm hBi.isHermitian hb.isHermitian
  rw [heq,hE] at hmain
  exact hmain

/-- Exact full subsingleton spin alignment with arbitrary (not assumed diagonal)
complex qubit density and arbitrary retained mixed states, every number of sites. -/
theorem singleton_general (p : Fin n→ℝ) (Q : Q2) (r : ℝ)
    (τ : RetStates n s) (σ : Sq (Phys n s))
    (hp : ∀i,0≤p i) (hp1 : ∑i,p i=1) (hQ : Q.PosSemidef) (hQ1 : rt Q=1)
    (hr : 0≤r) (hr1 : r≤1) (hτ : ∀i,(τ i).PosSemidef) (ht : ∀i,rt (τ i)=1)
    (hσ : σ.PosSemidef) (hσ1 : rt σ=1) :
    let a := canonical hQ.isHermitian
    let q := min (a.val false) (a.val true)
    binaryEntropy (r*q)+(r*q)*shannon p ≤
      S (genericSingleton_psd p Q r τ σ hp hQ hr hr1 hτ hσ).isHermitian := by
  obtain ⟨hq,hq1,U,hU,he⟩ := noise_eigenbasis Q hQ hQ1
  exact in_eigenbasis_entropy p Q _ r τ σ U hp hp1 hq hq1 hQ hU he hr hr1 hτ ht hσ hσ1

#print axioms singleton_general
end
end SpinEntropy
