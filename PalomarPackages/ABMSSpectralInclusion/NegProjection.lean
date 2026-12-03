module
public import NegCounts
public import NegSpectral

@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexOrder ComplexConjugate
namespace AbsoluteNegativity
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

theorem pureProj_psd(k m n:ℕ):(pureProj k m n).PosSemidef:=by
  unfold pureProj
  exact (Matrix.posSemidef_vecMulVec_self_star (copyVec k m n)).smul (by positivity)

theorem noiseProj_psd(k m n:ℕ):(noiseProj k m n).PosSemidef:=by
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro p
  unfold noiseDiag
  split_ifs<;>simp

theorem pureProj_trace {k m n:ℕ}(hk:k<m)(hmn:m≤n):
    (pureProj k m n).trace=1:=by
  unfold pureProj
  rw [Matrix.trace_smul,Matrix.trace_vecMulVec]
  have e:copyVec k m n ⬝ᵥ star (copyVec k m n)=((k:ℂ)+1):=by
    rw [dotProduct_comm];exact copy_mass hk hmn
  rw [e]
  change (1/((k:ℝ)+1):ℝ) • ((k:ℂ)+1)=1
  rw [Complex.real_smul]
  push_cast
  field_simp

theorem noiseProj_trace {k m n:ℕ}(hk:k<m)(hmn:m≤n):
    (noiseProj k m n).trace=(n:ℂ)*((m-k:ℕ):ℂ)-1:=by
  unfold noiseProj
  rw [trace_diagonal,sum_noiseDiag hk hmn]

theorem pureProj_idempotent {k m n:ℕ}(hk:k<m)(hmn:m≤n):
    pureProj k m n*pureProj k m n=pureProj k m n:=by
  unfold pureProj
  rw [Matrix.smul_mul,Matrix.mul_smul,vecMulVec_mul_vecMulVec,copy_mass hk hmn,vecMulVec_smul]
  ext p q
  simp only [Matrix.smul_apply,vecMulVec_apply]
  simp only [Complex.real_smul,smul_eq_mul]
  push_cast
  field_simp

theorem noiseProj_idempotent(k m n:ℕ):
    noiseProj k m n*noiseProj k m n=noiseProj k m n:=by
  unfold noiseProj
  rw [diagonal_mul_diagonal]
  congr
  funext p
  exact noise_square k m n p

theorem noise_mul_pure(k m n:ℕ):
    noiseProj k m n*pureProj k m n=0:=by
  unfold noiseProj pureProj
  rw [Matrix.mul_smul]
  ext p q
  simp only [Matrix.smul_apply,Matrix.diagonal_mul,vecMulVec_apply,zero_apply]
  change (1/((k:ℝ)+1):ℝ) •
     (noiseDiag k m n p*(copyVec k m n p*star (copyVec k m n) q))=0
  rw [←mul_assoc,noise_copy_zero,zero_mul,smul_zero]

theorem pure_mul_noise(k m n:ℕ):
    pureProj k m n*noiseProj k m n=0:=by
  have e:=congrArg Matrix.conjTranspose (noise_mul_pure k m n)
  rw [Matrix.conjTranspose_mul, (pureProj_psd k m n).isHermitian.eq,
    (noiseProj_psd k m n).isHermitian.eq,Matrix.conjTranspose_zero] at e
  exact e

theorem raw_psd(k m n:ℕ):(raw k m n).PosSemidef:=
  (pureProj_psd k m n).add (noiseProj_psd k m n)

theorem raw_idempotent {k m n:ℕ}(hk:k<m)(hmn:m≤n):
    raw k m n*raw k m n=raw k m n:=by
  unfold raw
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    pureProj_idempotent hk hmn,noiseProj_idempotent,pure_mul_noise,noise_mul_pure]
  simp

theorem raw_trace {k m n:ℕ}(hk:k<m)(hmn:m≤n):
    (raw k m n).trace=(n:ℂ)*((m-k:ℕ):ℂ):=by
  unfold raw;rw [trace_add,pureProj_trace hk hmn,noiseProj_trace hk hmn]
  ring

theorem state_psd(k m n:ℕ):(state k m n).PosSemidef:=by
  unfold state;exact (raw_psd k m n).smul (by positivity)

theorem state_trace {k m n:ℕ}(hk:k<m)(hmn:m≤n):
    (state k m n).trace=1:=by
  have hn:0<n:=by omega
  have hm:0<m-k:=Nat.sub_pos_of_lt hk
  have hp:0<(n:ℝ)*((m-k:ℕ):ℝ):=mul_pos (by exact_mod_cast hn) (by exact_mod_cast hm)
  unfold state
  rw [trace_smul,raw_trace hk hmn]
  rw [Complex.real_smul]
  push_cast
  have hn':(n:ℂ)≠0:=by exact_mod_cast (ne_of_gt hn)
  have hm':((m-k:ℕ):ℂ)≠0:=by exact_mod_cast (ne_of_gt hm)
  field_simp

theorem state_frob {k m n:ℕ}(hk:k<m)(hmn:m≤n):
    frobSq (state k m n)=1/((n:ℝ)*((m-k:ℕ):ℝ)):=by
  have hn:0<n:=by omega
  have hm:0<m-k:=Nat.sub_pos_of_lt hk
  have d:0<(n:ℝ)*((m-k:ℕ):ℝ):=mul_pos (by exact_mod_cast hn) (by exact_mod_cast hm)
  rw [←trace_frob,(state_psd k m n).isHermitian.eq]
  unfold state
  rw [Matrix.smul_mul,Matrix.mul_smul,raw_idempotent hk hmn,trace_smul,trace_smul,raw_trace hk hmn]
  rw [Complex.real_smul,Complex.real_smul]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero,mul_zero,add_zero]
  field_simp [d.ne']

#print axioms state_psd
#print axioms state_trace
#print axioms state_frob
end
end AbsoluteNegativity
