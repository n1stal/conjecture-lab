module
public import PlatypusWitnessBase
public import PlatypusTensor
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
set_option maxRecDepth 4000
set_option maxHeartbeats 2200000
variable {I S A B:Type}[Fintype I][DecidableEq I]
variable [Fintype S][DecidableEq S][Fintype A][DecidableEq A][Fintype B][DecidableEq B]

theorem inner_sum_l(v:S→I→ℂ)(w:I→ℂ):inner (∑s:S,v s) w=∑s:S,inner (v s) w:=by
  simp only[inner,Finset.sum_apply,map_sum,Finset.sum_mul]
  exact Finset.sum_comm
theorem inner_sum_r(v:I→ℂ)(w:S→I→ℂ):inner v (∑s:S,w s)=∑s:S,inner v (w s):=by
  simp only[inner,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_comm
theorem outer_sum_l(v:S→I→ℂ)(w:I→ℂ):outer (∑s:S,v s) w=∑s:S,outer (v s) w:=by
  ext i j
  simp[Finset.sum_apply,Finset.sum_mul,Matrix.sum_apply]
theorem outer_sum_r(v:I→ℂ)(w:S→I→ℂ):outer v (∑s:S,w s)=∑s:S,outer v (w s):=by
  ext i j
  simp[Finset.sum_apply,map_sum,Finset.mul_sum,Matrix.sum_apply]

theorem pt_sum(v:S→Op (A×B)):pt (∑i:S,v i)=∑i:S,pt (v i):=by
  ext i j
  simp[Matrix.sum_apply]

theorem crossP_expand(m:ℕ):crossP m=∑i:Fin m,(ketProj (firstKet m i)+ketProj (secondKet m i)):=by
  unfold crossP plusP minusP halfProjSum
  simp only[Finset.smul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ext a b
  simp only[plusKet,minusKet,proj_outer,outer_add_l,outer_add_r,outer_sub_l,outer_sub_r,
    Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
  ring

theorem crossK_expand(m:ℕ):crossK m=∑i:Fin m,(outer (firstKet m i) (secondKet m i)+outer (secondKet m i) (firstKet m i)):=by
  unfold crossK plusP minusP halfProjSum
  simp only[Finset.smul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ext a b
  simp only[plusKet,minusKet,proj_outer,outer_add_l,outer_add_r,outer_sub_l,outer_sub_r,
    Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
  ring

def ffKet(m:ℕ):Bip m→ℂ:=evec (none,none)
def diagKet(m:ℕ)(i:Fin m):Bip m→ℂ:=evec (some i,some i)
def omegaKet(m:ℕ):Bip m→ℂ:=(rconst m:ℂ) • ∑i:Fin m,diagKet m i

theorem ff_norm(m:ℕ):inner (ffKet m) (ffKet m)=1:=by simp[ffKet,evec]
theorem omega_norm{m:ℕ}(hm:0<m):inner (omegaKet m) (omegaKet m)=1:=by
  unfold omegaKet
  rw[inner_smul_l,inner_smul_r]
  simp only[Complex.conj_ofReal,inner_sum_l,inner_sum_r,diagKet,inner_evec,Prod.mk.injEq,Option.some.injEq,and_self,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have h:((rconst m:ℂ)*(rconst m:ℂ))*(m:ℂ)=1:=by exact_mod_cast rconst_square hm
  rw[←mul_assoc,h]

theorem ff_omega_zero(m:ℕ):inner (ffKet m) (omegaKet m)=0:=by
  simp[ffKet,omegaKet,inner_sum_r,diagKet,evec]
theorem omega_ff_zero(m:ℕ):inner (omegaKet m) (ffKet m)=0:=by
  simp[ffKet,omegaKet,inner_sum_l,diagKet,evec]

theorem first_ff_zero(m:ℕ)(i:Fin m):inner (firstKet m i) (ffKet m)=0:=by simp[firstKet,ffKet,evec]
theorem second_ff_zero(m:ℕ)(i:Fin m):inner (secondKet m i) (ffKet m)=0:=by simp[secondKet,ffKet,evec]
theorem ff_first_zero(m:ℕ)(i:Fin m):inner (ffKet m) (firstKet m i)=0:=by simp[firstKet,ffKet,evec]
theorem ff_second_zero(m:ℕ)(i:Fin m):inner (ffKet m) (secondKet m i)=0:=by simp[secondKet,ffKet,evec]
theorem first_omega_zero(m:ℕ)(i:Fin m):inner (firstKet m i) (omegaKet m)=0:=by
  simp[firstKet,omegaKet,inner_sum_r,diagKet,evec]
theorem second_omega_zero(m:ℕ)(i:Fin m):inner (secondKet m i) (omegaKet m)=0:=by
  simp[secondKet,omegaKet,inner_sum_r,diagKet,evec]
theorem omega_first_zero(m:ℕ)(i:Fin m):inner (omegaKet m) (firstKet m i)=0:=by
  simp[firstKet,omegaKet,inner_sum_l,diagKet,evec]
theorem omega_second_zero(m:ℕ)(i:Fin m):inner (omegaKet m) (secondKet m i)=0:=by
  simp[secondKet,omegaKet,inner_sum_l,diagKet,evec]

theorem pt_crossP(m:ℕ):pt (crossP m)=crossP m:=by
  rw[crossP_expand,pt_sum]
  apply sum_congr rfl
  intro i _
  simp[pt_add,firstKet,secondKet,pt_matrixUnit,evec]

def swapBlock(m:ℕ):Op (Bip m):=outer (ffKet m) (omegaKet m)+outer (omegaKet m) (ffKet m)

theorem pt_crossK(m:ℕ):(rconst m:ℂ) • pt (crossK m)=swapBlock m:=by
  unfold swapBlock omegaKet
  rw[outer_smul_r,outer_smul_l,Complex.conj_ofReal,outer_sum_r,outer_sum_l,←smul_add,
    crossK_expand,pt_sum,←Finset.sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  simp[pt_add,firstKet,secondKet,ffKet,diagKet,pt_matrixUnit,add_comm,evec]

theorem crossP_orth_left(m:ℕ)(v:Bip m→ℂ)
    (h1:∀i,inner (firstKet m i) v=0)(h2:∀i,inner (secondKet m i) v=0):
    crossP m*ketProj v=0:=by
  rw[crossP_expand,Matrix.sum_mul]
  simp only[Matrix.add_mul,proj_mul_proj,h1,h2,zero_smul,add_zero,Finset.sum_const_zero]
theorem crossP_orth_right(m:ℕ)(v:Bip m→ℂ)
    (h1:∀i,inner v (firstKet m i)=0)(h2:∀i,inner v (secondKet m i)=0):
    ketProj v*crossP m=0:=by
  rw[crossP_expand,Matrix.mul_sum]
  simp only[Matrix.mul_add,proj_mul_proj,h1,h2,zero_smul,add_zero,Finset.sum_const_zero]

theorem wholeBlock_complement{m:ℕ}(hm:0<m):
    (1-(crossP m+ketProj (ffKet m)+ketProj (omegaKet m))).PosSemidef:=by
  apply projector_complement_psd
  · exact (((crossP_psd m).add (ketProj_psd _)).add (ketProj_psd _)).isHermitian
  · simp only[Matrix.add_mul,Matrix.mul_add,crossP_idem,
      crossP_orth_left m (ffKet m) (first_ff_zero m) (second_ff_zero m),
      crossP_orth_left m (omegaKet m) (first_omega_zero m) (second_omega_zero m),
      crossP_orth_right m (ffKet m) (ff_first_zero m) (ff_second_zero m),
      crossP_orth_right m (omegaKet m) (omega_first_zero m) (omega_second_zero m),
      proj_idem _ (ff_norm m),proj_idem _ (omega_norm hm),proj_mul_proj,ff_omega_zero,omega_ff_zero,zero_smul,zero_add,add_zero]

theorem pt_witness_bound{m:ℕ}(hm:0<m):bounded (pt (witness m)) (kconst m):=by
  rw[witness_alt hm,pt_smul,pt_add,pt_smul,pt_crossP,pt_crossK]
  have hminus:(1-(crossP m+swapBlock m)).PosSemidef:=by
    have h:=(wholeBlock_complement hm).add (ketProj_psd (ffKet m-omegaKet m))
    convert h using 1
    ext i j
    simp only[swapBlock,proj_outer,outer_sub_l,outer_sub_r,Matrix.add_apply,Matrix.sub_apply]
    ring
  have hplus:(1+(crossP m+swapBlock m)).PosSemidef:=by
    have h:=((wholeBlock_complement hm).add ((crossP_psd m).add (crossP_psd m))).add (ketProj_psd (ffKet m+omegaKet m))
    convert h using 1
    ext i j
    simp only[swapBlock,proj_outer,outer_add_l,outer_add_r,Matrix.add_apply,Matrix.sub_apply]
    ring
  constructor
  · rw[←smul_sub]
    exact psd_smul_real hminus (kconst_pos hm).le
  · rw[←smul_add]
    exact psd_smul_real hplus (kconst_pos hm).le

theorem witness_trace_pair{m:ℕ}(hm:0<m):(witness m*omegaState m).trace=1:=by
  unfold witness omegaState
  simp only[Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,plusP_idem,minus_plus_zero,smul_zero,add_zero]
  rw[Matrix.trace_smul,plusP_trace,smul_eq_mul,div_mul_cancel₀ _ (by exact_mod_cast hm.ne')]

#print axioms pt_witness_bound
#print axioms witness_trace_pair
end
end PlatypusPPT
