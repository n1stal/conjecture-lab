module
public import PlatypusChannel
public import PlatypusVectors
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
namespace PlatypusPPT
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxHeartbeats 2200000
variable {I S:Type}[Fintype I][DecidableEq I][Fintype S][DecidableEq S]

abbrev Bip(m:ℕ):Type:=Label m×Label m

def firstKet(m:ℕ)(i:Fin m):Bip m→ℂ:=evec (none,some i)
def secondKet(m:ℕ)(i:Fin m):Bip m→ℂ:=evec (some i,none)
def plusKet(m:ℕ)(i:Fin m):Bip m→ℂ:=firstKet m i+secondKet m i
def minusKet(m:ℕ)(i:Fin m):Bip m→ℂ:=firstKet m i-secondKet m i

@[simp] theorem plus_inner(m:ℕ)(i j:Fin m):inner (plusKet m i) (plusKet m j)=if i=j then 2 else 0:=by
  by_cases h:i=j <;> simp[plusKet,firstKet,secondKet,evec,h,eq_comm] <;> norm_num
@[simp] theorem minus_inner(m:ℕ)(i j:Fin m):inner (minusKet m i) (minusKet m j)=if i=j then 2 else 0:=by
  by_cases h:i=j <;> simp[minusKet,firstKet,secondKet,evec,h,eq_comm] <;> norm_num
@[simp] theorem plus_minus_inner(m:ℕ)(i j:Fin m):inner (plusKet m i) (minusKet m j)=0:=by
  by_cases h:i=j <;> simp[plusKet,minusKet,firstKet,secondKet,evec,h,eq_comm] <;> norm_num
@[simp] theorem minus_plus_inner(m:ℕ)(i j:Fin m):inner (minusKet m i) (plusKet m j)=0:=by
  by_cases h:i=j <;> simp[plusKet,minusKet,firstKet,secondKet,evec,h,eq_comm] <;> norm_num

def halfProjSum(v:S→I→ℂ):Op I:=(1/2:ℂ) • ∑i:S,ketProj (v i)

theorem halfProjSum_psd(v:S→I→ℂ):(halfProjSum v).PosSemidef:=by
  unfold halfProjSum
  have h:=Matrix.posSemidef_sum univ (fun i:S=>fun _=>ketProj_psd (v i))
  exact h.smul (by norm_num [Complex.nonneg_iff])

theorem halfProjSum_herm(v:S→I→ℂ):(halfProjSum v).IsHermitian:=(halfProjSum_psd v).isHermitian

theorem halfProjSum_idem(v:S→I→ℂ)(h:∀i j,inner (v i) (v j)=if i=j then 2 else 0):
    halfProjSum v*halfProjSum v=halfProjSum v:=by
  let U:Op I:=∑i:S,ketProj (v i)
  have hh:U*U=(2:ℂ) • U:=by
    unfold U
    rw[Matrix.sum_mul]
    simp_rw[Matrix.mul_sum,proj_mul_proj,h,ite_smul,zero_smul]
    simp[Finset.smul_sum]
  change ((1/2:ℂ) • U)*((1/2:ℂ) • U)=(1/2:ℂ) • U
  rw[Matrix.smul_mul,Matrix.mul_smul,hh,smul_smul,smul_smul]
  congr 1;norm_num

theorem halfProjSum_trace(v:S→I→ℂ)(h:∀i,inner (v i) (v i)=2):
    (halfProjSum v).trace=(Fintype.card S:ℂ):=by
  unfold halfProjSum
  simp[Matrix.trace_smul,Matrix.trace_sum,h,smul_eq_mul,nsmul_eq_mul,Finset.card_univ]
  ring

theorem halfProjSum_orth(v w:S→I→ℂ)(h:∀i j,inner (v i) (w j)=0):halfProjSum v*halfProjSum w=0:=by
  unfold halfProjSum
  simp only[Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum,proj_mul_proj,h,zero_smul,Finset.sum_const_zero,smul_zero]

/-- Orthogonal plus/minus subspace projectors of the actual cross-label span. -/
def plusP(m:ℕ):Op (Bip m):=halfProjSum (plusKet m)
def minusP(m:ℕ):Op (Bip m):=halfProjSum (minusKet m)
def crossP(m:ℕ):Op (Bip m):=plusP m+minusP m
def crossK(m:ℕ):Op (Bip m):=plusP m-minusP m

theorem plusP_psd(m:ℕ):(plusP m).PosSemidef:=halfProjSum_psd _
theorem minusP_psd(m:ℕ):(minusP m).PosSemidef:=halfProjSum_psd _
theorem plusP_idem(m:ℕ):plusP m*plusP m=plusP m:=halfProjSum_idem _ (plus_inner m)
theorem minusP_idem(m:ℕ):minusP m*minusP m=minusP m:=halfProjSum_idem _ (minus_inner m)
theorem plus_minus_zero(m:ℕ):plusP m*minusP m=0:=halfProjSum_orth _ _ (plus_minus_inner m)
theorem minus_plus_zero(m:ℕ):minusP m*plusP m=0:=halfProjSum_orth _ _ (minus_plus_inner m)
theorem plusP_trace(m:ℕ):(plusP m).trace=(m:ℂ):=by
  simpa[plusP] using (halfProjSum_trace (plusKet m) (fun i=>by simp))
theorem crossP_psd(m:ℕ):(crossP m).PosSemidef:=(plusP_psd m).add (minusP_psd m)
theorem crossP_idem(m:ℕ):crossP m*crossP m=crossP m:=by
  unfold crossP
  simp[Matrix.add_mul,Matrix.mul_add,plusP_idem,minusP_idem,plus_minus_zero,minus_plus_zero]
theorem crossP_complement(m:ℕ):(1-crossP m).PosSemidef:=projector_complement_psd (crossP_psd m).isHermitian (crossP_idem m)

/-- Actual channel output for the balanced reference-input vector. -/
def omegaState(m:ℕ):Op (Bip m):=(1/(m:ℂ)) • plusP m

theorem omega_density{m:ℕ}(hm:0<m):density (omegaState m):=by
  constructor
  · unfold omegaState
    apply (plusP_psd m).smul
    rw[←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_div]
    exact Complex.nonneg_iff.mpr ⟨div_nonneg zero_le_one (Nat.cast_nonneg _),by simp⟩
  · unfold omegaState
    rw[Matrix.trace_smul,plusP_trace,smul_eq_mul]
    exact div_mul_cancel₀ _ (by exact_mod_cast hm.ne')

def witnessCoeff(m:ℕ):ℝ:=kconst m*(1-rconst m)
def witness(m:ℕ):Op (Bip m):=plusP m+(witnessCoeff m:ℂ) • minusP m

theorem witnessCoeff_nonneg{m:ℕ}(hm:0<m):0≤witnessCoeff m:=mul_nonneg (kconst_pos hm).le (sub_nonneg.mpr (rconst_le_one hm))
theorem witnessCoeff_le{m:ℕ}(hm:0<m):witnessCoeff m≤1:=by
  unfold witnessCoeff
  calc
    _≤ kconst m*1:=mul_le_mul_of_nonneg_left (by linarith[rconst_pos hm]) (kconst_pos hm).le
    _≤_:=by simpa using kconst_le_one hm

theorem witness_effect{m:ℕ}(hm:0<m):effect (witness m):=by
  refine ⟨(plusP_psd m).add (psd_smul_real (minusP_psd m) (witnessCoeff_nonneg hm)),?_⟩
  have h:((1-crossP m)+((1-witnessCoeff m:ℝ):ℂ) • minusP m).PosSemidef:=
    (crossP_complement m).add (psd_smul_real (minusP_psd m) (sub_nonneg.mpr (witnessCoeff_le hm)))
  convert h using 1
  ext i j
  simp[witness,crossP,Complex.ofReal_sub]
  ring

theorem witness_pair{m:ℕ}(hm:0<m):pairing (witness m) (omegaState m)=1:=by
  unfold pairing witness omegaState
  simp only[Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,plusP_idem,minus_plus_zero,smul_zero,add_zero]
  rw[Matrix.trace_smul,plusP_trace,smul_eq_mul,div_mul_cancel₀ _ (by exact_mod_cast hm.ne')]
  simp

theorem witness_alt{m:ℕ}(hm:0<m):witness m=(kconst m:ℂ) • (crossP m+(rconst m:ℂ) • crossK m):=by
  have h:((kconst m:ℂ)*(1+(rconst m:ℂ)))=1:=by
    have z:=Ck_mul hm
    unfold Cconst at z
    have zz:kconst m*(1+rconst m)=1:=by simpa only[mul_comm (kconst m) (1+rconst m)] using z
    exact_mod_cast zz
  ext i j
  simp only[witness,crossP,crossK,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,witnessCoeff,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  calc
    _=(kconst m:ℂ)*(1+(rconst m:ℂ))*plusP m i j+(kconst m:ℂ)*(1-(rconst m:ℂ))*minusP m i j:=by rw[h,one_mul]
    _=_:=by ring

#print axioms omega_density
#print axioms witness_effect
#print axioms witness_pair
#print axioms witness_alt
end
end PlatypusPPT
