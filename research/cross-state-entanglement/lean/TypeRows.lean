module
public import CrossWords
import Mathlib.Tactic.FieldSimp
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
namespace PlatypusPPT
namespace General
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

variable {m N:ℕ}

def typeMatrix (y:Coeff m) (t:CT m N):Op (WordPair m N):=
    typeCompress t (wordTensor (typeWitness y) N)
def typeEntry (y:Coeff m) (t:CT m N) (p q:WordPair m N):ℝ:=(typeMatrix y t p q).re

theorem typeEntry_exact (y:Coeff m) (hy:∀i,0≤y i) (hy1:∀i,y i≤1) (t:CT m N) (p q:WordPair m N):
    typeMatrix y t p q=(typeEntry y t p q:ℂ)∧0≤typeEntry y t p q:=by
  unfold typeEntry typeMatrix
  rw[typeProject_apply]
  by_cases ht:wordType p=t∧wordType q=t
  · rw[ite_eq_left ht]
    by_cases hp:isCross p
    · obtain ⟨f,o,rfl⟩:=hp
      by_cases hq:isCross q
      · obtain ⟨g,v,rfl⟩:=hq
        rw[witnessTensor_cross]
        by_cases h:f=g
        · rw[ite_eq_left h]
          simp only[Complex.ofReal_re,true_and]
          unfold flipWeight
          exact prod_nonneg fun j _=>by split_ifs <;> first | exact hy _ | exact zero_le_one
        · simp[h]
      · rw[wordTensor_nonCross_right (typeWitness_psd y hy hy1) (typeWitness_nonCross y) _ _ hq];simp
    · rw[wordTensor_nonCross (typeWitness_nonCross y) _ _ hp];simp
  · simp[ht]

theorem typeEntry_symm (y:Coeff m) (hy:∀i,0≤y i) (hy1:∀i,y i≤1) (t:CT m N) (p q:WordPair m N):
    typeEntry y t p q=typeEntry y t q p:=by
  have h:=typeCompress_psd t (wordTensor_psd (typeWitness_psd y hy hy1) N)
  have he:conj (typeMatrix y t q p)=typeMatrix y t p q:=congrFun (congrFun h.isHermitian p) q
  have hh:=congrArg Complex.re he
  simpa[typeEntry] using hh.symm

theorem typeMatrix_off (y:Coeff m) (hy:∀i,0≤y i) (hy1:∀i,y i≤1) (t:CT m N)
    (p q:WordPair m N) (h:¬(wordType p=t∧wordType q=t∧isCross p∧isCross q)):
    typeMatrix y t p q=0:=by
  unfold typeMatrix
  rw[typeProject_apply]
  by_cases ht:wordType p=t∧wordType q=t
  · rw[ite_eq_left ht]
    by_cases hp:isCross p
    · have hq:¬isCross q:=fun hc=>h ⟨ht.1,ht.2,hp,hc⟩
      exact wordTensor_nonCross_right (typeWitness_psd y hy hy1) (typeWitness_nonCross y) p q hq
    · exact wordTensor_nonCross (typeWitness_nonCross y) p q hp
  · simp[ht]

theorem row_neighbors (y:Coeff m) (hy:∀i,0≤y i) (hy1:∀i,y i≤1)
    (f:LabelTuple m N) (o:Orient N):
    ∑q:WordPair m N,typeEntry y (wordType (crossWord f o)) (crossWord f o) q
      =∑v:{p:Orient N // sameType f o p},flipWeight y f o v.val:=by
  classical
  let t:=wordType (crossWord f o)
  let S:Finset (WordPair m N):=univ.filter (fun q=>∃v:Orient N,sameType f o v∧q=crossWord f v)
  have hzero (q:WordPair m N) (h:q∉S):typeEntry y t (crossWord f o) q=0:=by
    unfold typeEntry typeMatrix
    rw[typeProject_apply]
    by_cases ht:wordType q=t
    · simp only[ht,and_self,ite_true]
      by_cases hq:isCross q
      · obtain ⟨g,v,rfl⟩:=hq
        rw[witnessTensor_cross]
        have hfg:f≠g:=by
          intro e;subst g
          apply h
          refine mem_filter.mpr ⟨mem_univ _,v,(crossWord_sameType f o v).1 ht.symm,rfl⟩
        simp[hfg]
      · rw[wordTensor_nonCross_right (typeWitness_psd y hy hy1) (typeWitness_nonCross y) _ _ hq];simp
    · simp[ht]
  have hS:(∑q∈S,typeEntry y t (crossWord f o) q)=∑q:WordPair m N,typeEntry y t (crossWord f o) q:=
    sum_subset (subset_univ _) (fun q _ hq=>hzero q hq)
  rw[←hS]
  symm
  apply sum_bij (fun v _=>crossWord f v.val)
  · intro v _;exact mem_filter.mpr ⟨mem_univ _,v.val,v.property,rfl⟩
  · intro a _ b _ h
    exact Subtype.ext (crossWord_inj h).2
  · intro q hq
    obtain ⟨v,hv,rfl⟩:=(mem_filter.mp hq).2
    exact ⟨⟨v,hv⟩,mem_univ _,rfl⟩
  · intro v _
    have ht:wordType (crossWord f v.val)=t:=((crossWord_sameType f o v.val).2 v.property).symm
    unfold typeEntry typeMatrix
    rw[typeProject_apply,ite_eq_left ⟨rfl,ht⟩,witnessTensor_cross,ite_eq_left rfl]
    exact (Complex.ofReal_re _).symm

theorem typeRow_exact (y:Coeff m) (hy:∀i,0≤y i) (hy1:∀i,y i≤1) (t:CT m N) (p:WordPair m N):
    ∑q:WordPair m N,typeEntry y t p q=
      if wordType p=t∧isCross p then typeRowValue y t else 0:=by
  classical
  by_cases hp:wordType p=t∧isCross p
  · rw[ite_eq_left hp,←hp.1]
    obtain ⟨f,o,rfl⟩:=hp.2
    rw[row_neighbors y hy hy1,all_flip_sum]
    unfold typeRowValue
    apply prod_congr rfl
    intro i _;rw[crossWord_countA,crossWord_countB]
  · simp only[hp,ite_false]
    apply sum_eq_zero
    intro q _
    unfold typeEntry
    rw[typeMatrix_off y hy hy1 t p q (fun h=>hp ⟨h.1,h.2.2.1⟩)]
    simp

theorem typeMatrix_upper (y:Coeff m) (hy:∀i,0≤y i) (hy1:∀i,y i≤1) (t:CT m N):
    (((typeRowValue y t:ℝ):ℂ) • typeProj t-typeMatrix y t).PosSemidef:=by
  have h:=row_psd_bound (typeEntry y t) (typeEntry_symm y hy hy1 t)
    (fun p q=>(typeEntry_exact y hy hy1 t p q).2) (typeRowValue y t) (fun p=>by
      rw[typeRow_exact y hy hy1];split_ifs <;> linarith[typeRowValue_ge_one y hy t])
  have he:realMatrix (typeEntry y t)=typeMatrix y t:=by ext p q;exact (typeEntry_exact y hy hy1 t p q).1.symm
  rw[he] at h
  have h' := typeCompress_psd t h
  have hi:typeCompress t (typeMatrix y t)=typeMatrix y t:=by
    ext p q
    unfold typeMatrix
    rw[typeProject_apply,typeProject_apply]
    by_cases h:wordType p=t∧wordType q=t <;> simp[h]
  rwa[typeCompress_sub,typeCompress_smul,typeCompress_one,hi] at h'

def normalizedTypeEffect (y:Coeff m) (t:CT m N):Op (WordPair m N):=
    ((1/typeRowValue y t:ℝ):ℂ) • typeMatrix y t

theorem normType_psd (y:Coeff m) (hy:∀i,0≤y i) (hy1:∀i,y i≤1) (t:CT m N):
    (normalizedTypeEffect y t).PosSemidef∧(typeProj t-normalizedTypeEffect y t).PosSemidef:=by
  have hL:0<typeRowValue y t:=(by norm_num : (0:ℝ)<1).trans_le (typeRowValue_ge_one y hy t)
  have hC:=typeCompress_psd t (wordTensor_psd (typeWitness_psd y hy hy1) N)
  have hInv:0≤1/typeRowValue y t:=div_nonneg zero_le_one hL.le
  refine ⟨psd_smul_real hC hInv,?_⟩
  have h:=psd_smul_real (typeMatrix_upper y hy hy1 t) hInv
  unfold normalizedTypeEffect
  rw[smul_sub,smul_smul,←Complex.ofReal_mul,div_mul_cancel₀ _ hL.ne',Complex.ofReal_one,one_smul] at h
  exact h

theorem normType_pt (y:Coeff m) (hy:∀i,0≤y i) (hySq:∑i:Fin m,y i*y i=1)
    (t:CT m N){K:ℕ}(hK:0<K) (hL:(K:ℝ)≤typeRowValue y t):
    (((1/(K:ℝ)):ℂ) • typeProj t-pt (normalizedTypeEffect y t)).PosSemidef∧
    (((1/(K:ℝ)):ℂ) • typeProj t+pt (normalizedTypeEffect y t)).PosSemidef:=by
  have hLp:0<typeRowValue y t:=(Nat.cast_pos.mpr hK).trans_le hL
  have h:=wordTensor_bounded (typeWitness_pt_bound y hySq) N
  rw[one_pow,←wordTensor_pt] at h
  have h1:=typeCompress_psd t h.1
  have h2:=typeCompress_psd t h.2
  rw[typeCompress_sub,typeCompress_smul,typeCompress_one,←typeCompress_pt] at h1
  rw[typeCompress_add,typeCompress_smul,typeCompress_one,←typeCompress_pt] at h2
  change ((1:ℂ) • typeProj t-pt (typeMatrix y t)).PosSemidef at h1
  change ((1:ℂ) • typeProj t+pt (typeMatrix y t)).PosSemidef at h2
  have hf:0≤1/typeRowValue y t:=div_nonneg zero_le_one hLp.le
  have hdelta:0≤1/(K:ℝ)-1/typeRowValue y t:=sub_nonneg.mpr (one_div_le_one_div_of_le (Nat.cast_pos.mpr hK) hL)
  have hP:=psd_smul_real (typeProj_psd t) hdelta
  constructor
  · have h':=hP.add (psd_smul_real h1 hf)
    convert h' using 1
    unfold normalizedTypeEffect
    rw[pt_smul]
    ext p q
    simp[Complex.ofReal_sub,mul_sub,sub_mul] <;> ring
  · have h':=hP.add (psd_smul_real h2 hf)
    convert h' using 1
    unfold normalizedTypeEffect
    rw[pt_smul]
    ext p q
    simp[Complex.ofReal_sub,mul_sub,sub_mul] <;> ring


#print axioms row_neighbors
#print axioms typeRow_exact
#print axioms normType_psd
#print axioms normType_pt

end
end General
end PlatypusPPT
