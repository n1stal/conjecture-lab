module
public import PlatypusWitnessPT
public import PlatypusSend
import Mathlib.Tactic.FieldSimp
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
variable {I J R:Type}[Fintype I][DecidableEq I][Fintype J][DecidableEq J][Fintype R][DecidableEq R]

def applyKet(K:Matrix J I ℂ)(v:R×I→ℂ):R×J→ℂ:=fun p=>∑i:I,K p.2 i*v (p.1,i)

theorem amp_adMap_proj (K:Matrix J I ℂ)(v:R×I→ℂ):
    amp (adMap K) (ketProj v)=ketProj (applyKet K v):=by
  ext ⟨a,i⟩ ⟨b,j⟩
  rw[amp_apply,adMap_apply]
  have h:block (ketProj v) a b=outer (fun k:I=>v (a,k)) (fun l:I=>v (b,l)):=by ext k l;rfl
  rw[h]
  unfold outer
  rw[Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
  change _=applyKet K v (a,i)*conj (applyKet K v (b,j))
  simp only[Matrix.vecMulVec_apply,Matrix.mulVec,Matrix.vecMul,dotProduct,Pi.star_apply,Matrix.conjTranspose_apply,Complex.star_def,applyKet,map_sum,map_mul]
  congr 1
  apply sum_congr rfl
  intro k _
  ring

theorem amp_channel_proj (m:ℕ)(v:R×Label m→ℂ):
    amp (channel m) (ketProj v)=∑i:Fin m,ketProj (applyKet (kraus m i) v):=by
  ext ⟨a,i⟩ ⟨b,j⟩
  rw[amp_apply]
  unfold channel
  simp only[LinearMap.sum_apply,Matrix.sum_apply]
  apply sum_congr rfl
  intro k _
  rw[←amp_adMap_proj,amp_apply]

def aconst:ℝ:=1/Real.sqrt 2
def bconst(m:ℕ):ℝ:=aconst*rconst m

theorem aconst_square:aconst*aconst=1/2:=by
  have h:Real.sqrt (2:ℝ)≠0:=(Real.sqrt_pos.2 (by norm_num)).ne'
  unfold aconst
  field_simp[h]
  nlinarith[Real.sq_sqrt (by norm_num : 0≤(2:ℝ))]

theorem bconst_square{m:ℕ}(hm:0<m):bconst m*bconst m=1/(2*(m:ℝ)):=by
  have h:(m:ℝ)≠0:=by exact_mod_cast hm.ne'
  unfold bconst
  calc
    _=(aconst*aconst)*(rconst m*rconst m):=by ring
    _=_:=by rw[aconst_square];field_simp[h];nlinarith[rconst_square hm]

/-- The actual normalized balanced reference-input vector. -/
def balanced(m:ℕ):Bip m→ℂ:=(aconst:ℂ) • (ffKet m+omegaKet m)

theorem balanced_norm{m:ℕ}(hm:0<m):inner (balanced m) (balanced m)=1:=by
  unfold balanced
  rw[inner_smul_l,inner_smul_r,Complex.conj_ofReal]
  simp only[inner_add_l,inner_add_r,ff_norm,omega_norm hm,ff_omega_zero,omega_ff_zero,zero_add,add_zero]
  have h:((aconst:ℂ)*(aconst:ℂ))=1/2:=by rw[←Complex.ofReal_mul,aconst_square];norm_num
  rw[←mul_assoc,h];ring

theorem balanced_density{m:ℕ}(hm:0<m):density (ketProj (balanced m)):=by
  refine ⟨ketProj_psd _,?_⟩
  rw[proj_outer,trace_outer,balanced_norm hm]

theorem balanced_ff(m:ℕ):balanced m (none,none)=(aconst:ℂ):=by
  simp[balanced,ffKet,omegaKet,diagKet,evec,Finset.sum_apply]
theorem balanced_fi(m:ℕ)(i:Fin m):balanced m (none,some i)=0:=by
  simp[balanced,ffKet,omegaKet,diagKet,evec,Finset.sum_apply]
theorem balanced_if(m:ℕ)(i:Fin m):balanced m (some i,none)=0:=by
  simp[balanced,ffKet,omegaKet,diagKet,evec,Finset.sum_apply]
theorem balanced_ij(m:ℕ)(i j:Fin m):balanced m (some i,some j)=if i=j then (bconst m:ℂ) else 0:=by
  by_cases h:i=j
  · subst j
    simp[balanced,ffKet,omegaKet,diagKet,evec,Finset.sum_apply,bconst]
  · simp[balanced,ffKet,omegaKet,diagKet,evec,Finset.sum_apply,bconst,h,Ne.symm h]

theorem applyKet_kraus(m:ℕ)(i:Fin m)(v:R×Label m→ℂ)(a:R)(j:Label m):
    applyKet (kraus m i) v (a,j)=(if j=some i then (rconst m:ℂ)*v (a,none) else 0)+
      (if j=none then v (a,some i) else 0):=by
  unfold applyKet
  simp only[kraus_entry,add_mul,Finset.sum_add_distrib,←mul_assoc,←Finset.mul_sum]
  by_cases h:j=some i <;> by_cases h0:j=none <;> simp_all [ite_mul]

theorem applyKet_balanced(m:ℕ)(i:Fin m):
    applyKet (kraus m i) (balanced m)=(bconst m:ℂ) • plusKet m i:=by
  ext ⟨a,b⟩
  rw[applyKet_kraus]
  cases a <;> cases b <;>
    simp[balanced_ff,balanced_fi,balanced_if,balanced_ij,plusKet,firstKet,secondKet,evec,bconst,mul_comm, mul_ite]

theorem actual_omega_output{m:ℕ}(hm:0<m):amp (channel m) (ketProj (balanced m))=omegaState m:=by
  rw[amp_channel_proj]
  simp only[applyKet_balanced,proj_outer,outer_smul_l,outer_smul_r,Complex.conj_ofReal,smul_smul]
  have h:((bconst m:ℂ)*(bconst m:ℂ))=1/(2*(m:ℂ)):=by rw[←Complex.ofReal_mul,bconst_square hm,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul];norm_num
  rw[h,←Finset.smul_sum]
  unfold omegaState plusP halfProjSum
  rw[smul_smul]
  have hm':(m:ℂ)≠0:=by exact_mod_cast hm.ne'
  congr 1
  field_simp[hm'] <;> ring

#print axioms actual_omega_output
#print axioms balanced_density
end
end PlatypusPPT
