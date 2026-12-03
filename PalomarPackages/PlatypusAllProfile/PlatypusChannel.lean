module
public import PlatypusMaps
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators Kronecker ComplexConjugate ComplexOrder MatrixOrder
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
set_option maxHeartbeats 2400000

variable {I J R:Type}[Fintype I][DecidableEq I][Fintype J][DecidableEq J][Fintype R][DecidableEq R]

def adMap (K:Matrix J I ℂ):QMap I J where
  toFun X:=K*X*Kᴴ
  map_add' X Y:=by rw[Matrix.mul_add,Matrix.add_mul]
  map_smul' t X:=by simp[Matrix.mul_smul,Matrix.smul_mul]
theorem adMap_apply(K:Matrix J I ℂ)(X:Op I):adMap K X=K*X*Kᴴ:=rfl

theorem sandwich_unit(K L:Matrix J I ℂ)(i j:I)(a b:J):
    (K*matrixUnit i j*Lᴴ) a b=K a i*conj (L b j):=by
  have hk (w:I):(K*matrixUnit i j) a w=if w=j then K a i else 0:=by
    by_cases h:w=j
    · subst w; simp[matrixUnit,Matrix.mul_single_apply_same]
    · simp[matrixUnit,Matrix.mul_single_apply_of_ne,h]
  simp[Matrix.mul_apply,hk,Matrix.conjTranspose_apply,Complex.star_def,ite_mul]

theorem adMap_CP(K:Matrix J I ℂ):CP (adMap K):=by
  have e:choi (adMap K)=ketProj (fun p:I×J=>K p.2 p.1):=by
    ext ⟨i,a⟩ ⟨j,b⟩
    rw[choi_apply,adMap_apply,sandwich_unit]
    rfl
  unfold CP;rw[e];exact ketProj_psd _

theorem CP.zero:CP (0:QMap I J):=by
  have e:choi (0:QMap I J)=0:=by ext ⟨i,a⟩ ⟨j,b⟩;simp
  unfold CP;rw[e];exact Matrix.PosSemidef.zero

theorem CP.sum {S:Type}(s:Finset S)(L:S→QMap I J)(h:∀i∈s,CP (L i)):CP (∑i∈s,L i):=by
  classical
  induction s using Finset.induction_on with
  | empty => simp only[Finset.sum_empty]; exact CP.zero
  | @insert a s ha ih =>
    rw[Finset.sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun i hi=>h i (mem_insert_of_mem hi))

theorem CP.smulReal {L:QMap I J}(hL:CP L){c:ℝ}(hc:0≤c):CP ((c:ℂ) • L):=by
  unfold CP at *;rw[choi_smul];exact psd_smul_real hL hc

def idQ : QMap I I:=LinearMap.id
@[simp] theorem idQ_apply(X:Op I):idQ X=X:=rfl
theorem idQ_CP:CP (idQ:QMap I I):=by
  have e:(adMap (1:Op I))=idQ:=by ext X; simp[adMap_apply,idQ]
  rw[←e];exact adMap_CP _

def transQ : QMap I I where
  toFun X:=Xᵀ
  map_add' X Y:=rfl
  map_smul' t X:=rfl
@[simp] theorem transQ_apply(X:Op I):transQ X=Xᵀ:=rfl

abbrev Label(m:ℕ):Type:=Option (Fin m)
def rconst(m:ℕ):ℝ:=1/Real.sqrt m
def Cconst(m:ℕ):ℝ:=1+rconst m
def kconst(m:ℕ):ℝ:=1/Cconst m

theorem rconst_pos{m:ℕ}(hm:0<m):0<rconst m:=by
  unfold rconst;exact one_div_pos.mpr (Real.sqrt_pos.2 (by exact_mod_cast hm))
theorem rconst_le_one{m:ℕ}(hm:0<m):rconst m≤1:=by
  have h:(1:ℝ)≤m:=by exact_mod_cast hm
  have s:1≤Real.sqrt (m:ℝ):=by simpa using Real.sqrt_le_sqrt h
  unfold rconst
  simpa using one_div_le_one_div_of_le zero_lt_one s

theorem rconst_square{m:ℕ}(hm:0<m):rconst m*rconst m*(m:ℝ)=1:=by
  have p:(0:ℝ)<m:=by exact_mod_cast hm
  have hs:=Real.sq_sqrt p.le
  have hn:Real.sqrt (m:ℝ)≠0:=(Real.sqrt_pos.2 p).ne'
  unfold rconst
  field_simp [hn]
  nlinarith

theorem Cconst_pos{m:ℕ}(hm:0<m):0<Cconst m:=by unfold Cconst;linarith[rconst_pos hm]
theorem kconst_pos{m:ℕ}(hm:0<m):0<kconst m:=one_div_pos.mpr (Cconst_pos hm)
theorem kconst_le_one{m:ℕ}(hm:0<m):kconst m≤1:=by
  have h:1≤Cconst m:=by unfold Cconst;linarith[rconst_pos hm]
  unfold kconst
  simpa using one_div_le_one_div_of_le zero_lt_one h
theorem Ck_mul{m:ℕ}(hm:0<m):Cconst m*kconst m=1:=by unfold kconst;field_simp [(Cconst_pos hm).ne']

def kraus (m:ℕ)(i:Fin m):Op (Label m):=(rconst m:ℂ) • matrixUnit (some i) none+matrixUnit none (some i)
/-- The actual Kraus map from Leditzky et al. Eq (120), with flag labels relabeled none. -/
def channel (m:ℕ):QMap (Label m) (Label m):=∑i:Fin m,adMap (kraus m i)

theorem channel_CP(m:ℕ):CP (channel m):=by unfold channel;apply CP.sum;intro i _;exact adMap_CP _

theorem kraus_entry (m:ℕ)(i:Fin m)(p q:Label m):kraus m i p q=
    (rconst m:ℂ)*(if p=some i ∧ q=none then 1 else 0)+(if p=none ∧ q=some i then 1 else 0):=by
  simp[kraus]

theorem unit_sandwich (X:Op I)(a b c d:I):matrixUnit a b*X*(matrixUnit c d)ᴴ=(X b d) • matrixUnit a c:=by
  ext i j
  by_cases hi:i=a <;> by_cases hj:j=c
  · subst i;subst j
    simp[matrixUnit,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.single_apply,Complex.star_def,ite_and,ite_mul,mul_ite,eq_comm]
  · simp_all [matrixUnit,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.single_apply,Complex.star_def,ite_and,ite_mul,mul_ite,eq_comm]
  · simp_all [matrixUnit,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.single_apply,Complex.star_def,ite_and,ite_mul,mul_ite,eq_comm]
  · simp_all [matrixUnit,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.single_apply,Complex.star_def,ite_and,ite_mul,mul_ite,eq_comm]

theorem kraus_expand (m:ℕ)(i:Fin m)(X:Op (Label m)):
    adMap (kraus m i) X=
      (((rconst m:ℂ)*(rconst m:ℂ))*X none none) • matrixUnit (some i) (some i)+
      ((rconst m:ℂ)*X none (some i)) • matrixUnit (some i) none+
      ((rconst m:ℂ)*X (some i) none) • matrixUnit none (some i)+
      X (some i) (some i) • matrixUnit none none:=by
  let U:Op (Label m):=matrixUnit (some i) none
  let V:Op (Label m):=matrixUnit none (some i)
  let a:ℂ:=(rconst m:ℂ)
  have ha:star a=a:=by simp[a,Complex.star_def]
  change (a • U+V)*X*(a • U+V)ᴴ=_
  rw[Matrix.conjTranspose_add,Matrix.conjTranspose_smul,ha]
  simp only[Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have e1:U*X*Uᴴ=X none none • matrixUnit (some i) (some i):=unit_sandwich _ _ _ _ _
  have e2:U*X*Vᴴ=X none (some i) • matrixUnit (some i) none:=unit_sandwich _ _ _ _ _
  have e3:V*X*Uᴴ=X (some i) none • matrixUnit none (some i):=unit_sandwich _ _ _ _ _
  have e4:V*X*Vᴴ=X (some i) (some i) • matrixUnit none none:=unit_sandwich _ _ _ _ _
  rw[e1,e2,e3,e4]
  ext p q
  simp only[Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,a]
  ring

theorem channel_ff(m:ℕ)(X:Op (Label m)):channel m X none none=∑i:Fin m,X (some i) (some i):=by
  simp[channel,LinearMap.sum_apply,Matrix.sum_apply,kraus_expand,matrixUnit_apply]
theorem channel_if(m:ℕ)(X:Op (Label m))(i:Fin m):channel m X (some i) none=(rconst m:ℂ)*X none (some i):=by
  simp[channel,LinearMap.sum_apply,Matrix.sum_apply,kraus_expand,matrixUnit_apply,mul_ite,Finset.sum_ite_eq]
theorem channel_fi(m:ℕ)(X:Op (Label m))(i:Fin m):channel m X none (some i)=(rconst m:ℂ)*X (some i) none:=by
  simp[channel,LinearMap.sum_apply,Matrix.sum_apply,kraus_expand,matrixUnit_apply,mul_ite,Finset.sum_ite_eq]
theorem channel_ij(m:ℕ)(X:Op (Label m))(i j:Fin m):channel m X (some i) (some j)=
    if i=j then (rconst m:ℂ)*(rconst m:ℂ)*X none none else 0:=by
  by_cases h:i=j
  · subst j;simp[channel,LinearMap.sum_apply,Matrix.sum_apply,kraus_expand,matrixUnit_apply,mul_ite,Finset.sum_ite_eq]
  · simp[channel,LinearMap.sum_apply,Matrix.sum_apply,kraus_expand,matrixUnit_apply,mul_ite,Finset.sum_ite_eq,h]
    apply sum_eq_zero
    intro l _
    by_cases hl:i=l
    · subst l; simp[h,Ne.symm h]
    · simp[hl]

theorem channel_TP{m:ℕ}(hm:0<m):TP (channel m):=by
  intro X
  simp only[Matrix.trace,Matrix.diag,Fintype.sum_option,channel_ff,channel_ij,ite_true]
  simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h:((rconst m:ℂ)*(rconst m:ℂ))*(m:ℂ)=1:=by exact_mod_cast rconst_square hm
  calc
    _= X none none*((rconst m:ℂ)*(rconst m:ℂ)*(m:ℂ))+(∑i:Fin m,X (some i) (some i)) :=by ring
    _=_:=by rw[h,mul_one]

def diagPart(m:ℕ):QMap (Label m) (Label m):=∑i:Fin m, (
    measurePrepare (matrixUnit none none) (((rconst m:ℂ)*(rconst m:ℂ)) • matrixUnit (some i) (some i))+
    measurePrepare (matrixUnit (some i) (some i)) (matrixUnit none none))

theorem unit_diag_psd(i:I):(matrixUnit i i).PosSemidef:=by
  have e:matrixUnit i i=ketProj (fun j:I=>if j=i then 1 else 0):=by
    ext a b
    by_cases ha:a=i <;> by_cases hb:b=i <;> simp[ketProj,Matrix.vecMulVec_apply,ha,hb,Complex.star_def]
  rw[e];exact ketProj_psd _

theorem diagPart_CP(m:ℕ):CP (diagPart m):=by
  unfold diagPart;apply CP.sum;intro i _
  apply CP.add
  · apply measurePrepare_CP (unit_diag_psd none)
    rw[←Complex.ofReal_mul]
    exact psd_smul_real (unit_diag_psd (some i)) (mul_self_nonneg _)
  · exact measurePrepare_CP (unit_diag_psd (some i)) (unit_diag_psd none)

theorem diagPart_apply(m:ℕ)(X:Op (Label m)):diagPart m X=
    ∑i:Fin m, ((((rconst m:ℂ)*(rconst m:ℂ))*X none none) • matrixUnit (some i) (some i)+
      X (some i) (some i) • matrixUnit none none):=by
  unfold diagPart
  simp only[LinearMap.sum_apply,LinearMap.add_apply,measurePrepare,LinearMap.coe_mk,AddHom.coe_mk]
  have h(i:Label m):(matrixUnit i i*X).trace=X i i:=by rw[Matrix.trace_mul_comm,trace_mul_unit]
  simp only[h,smul_smul]
  apply sum_congr rfl
  intro i _
  congr 1 <;> ring

theorem diagPart_ff(m:ℕ)(X:Op (Label m)):diagPart m X none none=∑i:Fin m,X (some i) (some i):=by
  simp[diagPart_apply,Matrix.sum_apply,matrixUnit_apply]
theorem diagPart_if(m:ℕ)(X:Op (Label m))(i:Fin m):diagPart m X (some i) none=0:=by
  simp[diagPart_apply,Matrix.sum_apply,matrixUnit_apply]
theorem diagPart_fi(m:ℕ)(X:Op (Label m))(i:Fin m):diagPart m X none (some i)=0:=by
  simp[diagPart_apply,Matrix.sum_apply,matrixUnit_apply]
theorem diagPart_ij(m:ℕ)(X:Op (Label m))(i j:Fin m):diagPart m X (some i) (some j)=
    if i=j then (rconst m:ℂ)*(rconst m:ℂ)*X none none else 0:=by
  by_cases h:i=j
  · subst j;simp[diagPart_apply,Matrix.sum_apply,matrixUnit_apply,mul_ite,Finset.sum_ite_eq]
  · simp[diagPart_apply,Matrix.sum_apply,matrixUnit_apply,mul_ite,h]
    apply sum_eq_zero
    intro l _
    by_cases hl:i=l
    · subst l; simp[h,Ne.symm h]
    · simp[hl]

theorem diagPart_TP{m:ℕ}(hm:0<m):TP (diagPart m):=by
  intro X
  have e:(diagPart m X).trace=(channel m X).trace:=by
    simp[Matrix.trace,Matrix.diag,Fintype.sum_option,diagPart_ff,channel_ff,diagPart_ij,channel_ij]
  rw[e];exact channel_TP hm X

def zsign(m:ℕ)(i:Label m):ℂ:=if i=none then 1 else -1
def zmat(m:ℕ):Op (Label m):=diagonal (zsign m)

theorem zmat_ad_apply(m:ℕ)(X:Op (Label m))(i j:Label m):adMap (zmat m) X i j=zsign m i*X i j*zsign m j:=by
  simp[adMap_apply,zmat,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.diagonal_conjTranspose,zsign,Complex.star_def,apply_ite conj]

theorem zmat_TP(m:ℕ):TP (adMap (zmat m)):=by
  intro X;unfold Matrix.trace Matrix.diag
  apply sum_congr rfl
  intro i _;rw[zmat_ad_apply]
  cases i <;> simp[zsign]

def plusMap(m:ℕ):QMap (Label m) (Label m):=diagPart m+(((rconst m/2:ℝ):ℂ) • idQ)
def minusMap(m:ℕ):QMap (Label m) (Label m):=((rconst m/2:ℝ):ℂ) • adMap (zmat m)

theorem plusMap_CP{m:ℕ}(hm:0<m):CP (plusMap m):=
  (diagPart_CP m).add (idQ_CP.smulReal (by linarith[rconst_pos hm]))
theorem minusMap_CP{m:ℕ}(hm:0<m):CP (minusMap m):=
  (adMap_CP _).smulReal (by linarith[rconst_pos hm])

/-- Explicit difference of two actual CP maps, giving the transposition budget. -/
theorem transpose_channel(m:ℕ):transQ.comp (channel m)=plusMap m-minusMap m:=by
  ext X i j
  cases i <;> cases j <;>
    simp[plusMap,minusMap,LinearMap.comp_apply,channel_ff,channel_if,channel_fi,channel_ij,diagPart_ff,diagPart_if,diagPart_fi,diagPart_ij,
      zmat_ad_apply,zsign,Matrix.transpose_apply,Complex.ofReal_div,eq_comm] <;> ring

theorem plusMap_trace{m:ℕ}(hm:0<m)(X:Op (Label m)):(plusMap m X).trace=((1+rconst m/2:ℝ):ℂ)*X.trace:=by
  simp[plusMap,diagPart_TP hm X,Complex.ofReal_add,Complex.ofReal_div];ring
theorem minusMap_trace(m:ℕ)(X:Op (Label m)):(minusMap m X).trace=((rconst m/2:ℝ):ℂ)*X.trace:=by
  simp[minusMap,zmat_TP m X]

#print axioms channel_CP
#print axioms channel_TP
#print axioms transpose_channel
end
end PlatypusPPT
