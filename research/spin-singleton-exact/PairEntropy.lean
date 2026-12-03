import GramEntropy
open Matrix Finset Filter Set
open scoped BigOperators ComplexConjugate ComplexOrder Topology
namespace SpinEntropy
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma diagPSD_iff (a : n→ℝ) : (rd a).PosSemidef ↔ ∀i,0≤a i := by
  rw [rd,Matrix.posSemidef_diagonal_iff]
  simp [Complex.nonneg_iff]

lemma QSpec.conj_back {A : Sq n} (s : QSpec A) (X : Sq n) :
    s.U*(s.Uᴴ*X*s.U)*s.Uᴴ=X := by
  simp only [← Matrix.mul_assoc]
  rw [s.right,one_mul,Matrix.mul_assoc,s.right,mul_one]

lemma QSpec.polyPSD {A : Sq n} (s : QSpec A) (c : ℝ) :
    (c•A-A*A).PosSemidef ↔ ∀ i,0≤c*s.val i-(s.val i)^2 := by
  have hsq : s.Uᴴ*(A*A)*s.U=rd (fun i => (s.val i)^2) := by
    calc
      s.Uᴴ*(A*A)*s.U = s.Uᴴ*(A*(s.U*s.Uᴴ)*A)*s.U := by rw [s.right,mul_one]
      _ = (s.Uᴴ*A*s.U)*(s.Uᴴ*A*s.U) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [s.conj_diag]
        simp [rd,Matrix.diagonal_mul_diagonal,pow_two,← Complex.ofReal_mul]
  have hconj : s.Uᴴ*(c•A-A*A)*s.U = rd (fun i => c*s.val i-(s.val i)^2) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,Matrix.smul_mul,s.conj_diag,hsq]
    ext i j
    by_cases hij : i=j <;> simp [rd,Matrix.diagonal,hij,Complex.real_smul]
  constructor
  · intro hp
    have hh := hp.conjTranspose_mul_mul_same s.U
    rw [hconj,diagPSD_iff] at hh
    exact hh
  · intro hv
    have hh : (rd (fun i => c*s.val i-(s.val i)^2)).PosSemidef := (diagPSD_iff _).2 hv
    rw [← hconj] at hh
    have hp := hh.mul_mul_conjTranspose_same s.U
    rwa [s.conj_back] at hp

lemma trace_cap_eigs {A : Sq n} (s : QSpec A) (hpos : ∀ i,0≤s.val i) (hm : rt A=1) (i : n) :
    s.val i≤1 := by
  have he := Finset.single_le_sum (f:=s.val) (fun j _ => hpos j) (Finset.mem_univ i)
  rwa [← s.rt_eq,hm] at he

lemma entropy_cap {A : Sq n} (s : QSpec A) (hpos : ∀ i,0≤s.val i) (hm : rt A=1)
    (hcap : ∀ i,s.val i≤1/2) : Real.log 2 ≤ entropyQ s := by
  have he (i : n) : s.val i*Real.log 2 ≤ Real.negMulLog (s.val i) := by
    by_cases hi : s.val i=0
    · simp [hi,Real.negMulLog]
    · have hh := Real.log_le_log (lt_of_le_of_ne (hpos i) (Ne.symm hi)) (hcap i)
      rw [one_div,Real.log_inv] at hh
      have := mul_le_mul_of_nonneg_left hh (hpos i)
      simp [Real.negMulLog]
      linarith
  have h := Finset.sum_le_sum (fun i (_:i∈Finset.univ) => he i)
  simpa [← Finset.sum_mul,← s.rt_eq,hm,entropyQ] using h

theorem orthogonal_pair_entropy (F E : Sq n) (hF : F.PosSemidef) (hE : E.PosSemidef)
    (hF1 : rt F=1) (hE1 : rt E=1) (hFE : F*E=0) (hEF : E*F=0) :
    ∀ (s : QSpec ((1/2:ℝ)•(F+E))), Real.log 2≤entropyQ s := by
  let K : Sq n := (1/2:ℝ)•(F+E)
  let a := canonical hF.isHermitian
  let b := canonical hE.isHermitian
  have hK : K.PosSemidef := (hF.add hE).smul (by norm_num)
  have hF2 : ((1:ℝ)•F-F*F).PosSemidef := (a.polyPSD 1).2 (fun i => by
    have hi := trace_cap_eigs a (canonical_nonneg hF) hF1 i
    nlinarith [mul_nonneg (canonical_nonneg hF i) (sub_nonneg.mpr hi)])
  have hE2 : ((1:ℝ)•E-E*E).PosSemidef := (b.polyPSD 1).2 (fun i => by
    have hi := trace_cap_eigs b (canonical_nonneg hE) hE1 i
    nlinarith [mul_nonneg (canonical_nonneg hE i) (sub_nonneg.mpr hi)])
  have hEq : (1/2:ℝ)•K-K*K =
      (1/4:ℝ)•(((1:ℝ)•F-F*F)+((1:ℝ)•E-E*E)) := by
    unfold K
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.add_mul,Matrix.mul_add,
      hFE,hEF,zero_add,add_zero,one_smul]
    ext i j
    simp [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Complex.real_smul]
    ring
  have hp : ((1/2:ℝ)•K-K*K).PosSemidef := hEq ▸ (hF2.add hE2).smul (by norm_num)
  have hKm : rt K=1 := by norm_num [K,hF1,hE1]
  let s₀ := canonical hK.isHermitian
  have hCap (i : n) : s₀.val i≤1/2 := by
    have hh := (s₀.polyPSD (1/2)).1 hp i
    have hpos := canonical_nonneg hK i
    by_contra hn
    push Not at hn
    have hmul := mul_pos (sub_pos.mpr hn) (show 0<s₀.val i by linarith)
    nlinarith
  intro s
  rw [entropyQ_eq s s₀]
  exact entropy_cap s₀ (canonical_nonneg hK) hKm hCap

#print axioms orthogonal_pair_entropy
end
end SpinEntropy
