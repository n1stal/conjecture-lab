module
public import CrossDistillCapacity
import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Nat.Choose.Vandermonde
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
namespace PlatypusPPT
namespace General
namespace Cross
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

def ones (m:ℕ):Coeff m:=fun _=>1
theorem ones_nonneg (m:ℕ):∀i,0≤ones m i:=fun _=>zero_le_one
theorem ones_le_one (m:ℕ):∀i,ones m i≤1:=fun _=>le_rfl

/-- Physical balanced-support envelope; the factor two in the
normalized balanced projector is absorbed into this witness.
Its own partial transpose is an actual involutory permutation. -/
def costEnvelope (m:ℕ):Op (Bip m):=
  crossP m+ketProj (ffKet m)+ketProj (weightedDiag (ones m))

theorem costEnvelope_dominates (m:ℕ):
    (costEnvelope m-pt (typeWitness (ones m))).PosSemidef∧
    (costEnvelope m+pt (typeWitness (ones m))).PosSemidef:=by
  rw[pt_typeWitness]
  constructor
  · have he:costEnvelope m-(crossP m+typeSwap (ones m))=
        ketProj (ffKet m-weightedDiag (ones m)):=by
      ext i j
      simp only[costEnvelope,typeSwap,proj_outer,outer_sub_l,outer_sub_r,Matrix.add_apply,Matrix.sub_apply]
      ring
    rw[he];exact ketProj_psd _
  · have he:costEnvelope m+(crossP m+typeSwap (ones m))=
        (crossP m+crossP m)+ketProj (ffKet m+weightedDiag (ones m)):=by
      ext i j
      simp only[costEnvelope,typeSwap,proj_outer,outer_add_l,outer_add_r,Matrix.add_apply]
      ring
    rw[he];exact ((crossP_psd m).add (crossP_psd m)).add (ketProj_psd _)

def costPerm (p:Bip m):Bip m:=
  match p with
  | (some i,some j)=>(some j,some i)
  | (none,x)=>(none,x)
  | (some i,none)=>(some i,none)

theorem costPerm_involutive (p:Bip m):costPerm (costPerm p)=p:=by
  rcases p with ⟨a,b⟩;cases a <;> cases b <;> rfl

theorem fullDiag_apply (p:Bip m):weightedDiag (ones m) p=
    if ∃i:Fin m,p=(some i,some i) then 1 else 0:=by
  rcases p with ⟨a,b⟩
  cases a <;> cases b
  all_goals simp[weightedDiag,ones,diagKet,evec,Finset.sum_apply]
  all_goals split_ifs <;> simp_all [Finset.filter_eq,Finset.filter_eq']

theorem costEnvelope_pt_apply (p q:Bip m):
    pt (costEnvelope m) p q=if costPerm p=q then 1 else 0:=by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rw[costEnvelope,pt_add,pt_add,pt_crossP]
  simp only[Matrix.add_apply,pt_apply,proj_outer,outer_apply,fullDiag_apply]
  rw[crossP_expand]
  cases a <;> cases b <;> cases c <;> cases d
  all_goals simp[costPerm,ffKet,firstKet,secondKet,evec,Matrix.sum_apply,eq_comm]
  all_goals split_ifs <;> try simp_all [Finset.filter_eq,Finset.filter_eq']
  all_goals
    rename_i a b hab
    have h:(Finset.univ.filter (fun x:Fin m=>a=x∧b=x))=∅:=by
      apply Finset.filter_eq_empty_iff.mpr
      intro x _ hx
      exact hab (hx.1.trans hx.2.symm)
    simp [h]

/-- Generic Hermitian involution lemma used for the exact permutation
rather than bounding an arbitrary matrix by its row count. -/
theorem hermitian_involution_bounded {I:Type}[Fintype I][DecidableEq I]
    (H:Op I)(hh:H.IsHermitian)(hs:H*H=1):bounded H 1:=by
  constructor
  · simp only[Complex.ofReal_one,one_smul]
    have he: ((1:Op I)-H)ᴴ*(1-H)=(2:ℂ) • (1-H):=by
      rw[Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hh.eq]
      calc
        _=1-H-H+H*H:=by noncomm_ring
        _=_:=by rw[hs];ext i j;simp;ring
    have h:=Matrix.posSemidef_conjTranspose_mul_self ((1:Op I)-H)
    rw[he] at h
    have h' := psd_smul_real h (by norm_num : (0:ℝ)≤1/2)
    simpa[smul_smul] using h'
  · simp only[Complex.ofReal_one,one_smul]
    have he: ((1:Op I)+H)ᴴ*(1+H)=(2:ℂ) • (1+H):=by
      rw[Matrix.conjTranspose_add,Matrix.conjTranspose_one,hh.eq]
      calc
        _=1+H+H+H*H:=by noncomm_ring
        _=_:=by rw[hs];ext i j;simp;ring
    have h:=Matrix.posSemidef_conjTranspose_mul_self ((1:Op I)+H)
    rw[he] at h
    have h' := psd_smul_real h (by norm_num : (0:ℝ)≤1/2)
    simpa[smul_smul] using h'

theorem costEnvelope_pt_bound (m:ℕ):bounded (pt (costEnvelope m)) 1:=by
  apply hermitian_involution_bounded
  · ext p q
    simp only[Matrix.conjTranspose_apply,costEnvelope_pt_apply,Complex.star_def]
    have he:costPerm q=p↔costPerm p=q:=by
      constructor <;> intro h <;> rw[←h,costPerm_involutive]
    by_cases h:costPerm p=q <;> simp [h,he]
  · ext p q
    simp only[Matrix.mul_apply,costEnvelope_pt_apply,Matrix.one_apply]
    calc
      _=∑j:Bip m,if costPerm p=j then (if costPerm j=q then (1:ℂ) else 0) else 0:=by
        apply sum_congr rfl;intro j _;split_ifs <;> simp
      _=_:=by simp[Finset.sum_ite_eq',costPerm_involutive]

/-- Tensor ± domination without assuming that the transposed
support operator itself is positive. -/
theorem wordTensor_domination (X Y:Op (Bip m))
    (hm:(Y-X).PosSemidef)(hp:(Y+X).PosSemidef)(N:ℕ):
    (wordTensor Y N-wordTensor X N).PosSemidef∧
    (wordTensor Y N+wordTensor X N).PosSemidef:=by
  have hPow (r:ℕ):
      (powBip Y r-powBip X r).PosSemidef∧(powBip Y r+powBip X r).PosSemidef:=by
    induction r with
    | zero=>
      simp only[powBip,sub_self]
      exact ⟨Matrix.PosSemidef.zero,Matrix.PosSemidef.one.add Matrix.PosSemidef.one⟩
    | succ r ih=>
      have h1:=psd_smul_real ((btensor_psd hp ih.1).add (btensor_psd hm ih.2)) (by norm_num: (0:ℝ)≤1/2)
      have h2:=psd_smul_real ((btensor_psd hp ih.2).add (btensor_psd hm ih.1)) (by norm_num: (0:ℝ)≤1/2)
      constructor
      · change (btensor Y (powBip Y r)-btensor X (powBip X r)).PosSemidef
        convert h1 using 1
        ext i j
        simp only[powBip,btensor_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_one]
        field_simp <;> norm_num <;> ring
      · change (btensor Y (powBip Y r)+btensor X (powBip X r)).PosSemidef
        convert h2 using 1
        ext i j
        simp only[powBip,btensor_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_one]
        field_simp <;> norm_num <;> ring
  let e:WordPair m N≃Reg (Label m) N×Reg (Label m) N:=(wordReg (Label m) N).prodCongr (wordReg (Label m) N)
  rw[wordTensor_relabel,wordTensor_relabel]
  exact ⟨relabel_psd e (hPow N).1,relabel_psd e (hPow N).2⟩

/-- Exact compression of the balanced support separates its
ordinary PPT overlap from its own partial-transpose operator norm. -/
theorem type_cost_overlap (t:CT m N){σ:Op (WordPair m N)}
    (hσ:density σ)(hP:(pt σ).PosSemidef):
    pairing (normalizedTypeEffect (ones m) t) σ≤1/typeRowValue (ones m) t:=by
  let Y:=typeCompress t (wordTensor (costEnvelope m) N)
  let W:=typeMatrix (ones m) t
  let L:=typeRowValue (ones m) t
  have hdom:=wordTensor_domination (pt (typeWitness (ones m))) (costEnvelope m)
      (costEnvelope_dominates m).1 (costEnvelope_dominates m).2 N
  have h:=typeCompress_psd t hdom.1
  rw[typeCompress_sub,←wordTensor_pt,←typeCompress_pt] at h
  change (Y-pt W).PosSemidef at h
  have hb:=wordTensor_bounded (costEnvelope_pt_bound m) N
  rw[one_pow,←wordTensor_pt] at hb
  have h1:=typeCompress_psd t hb.1
  rw[typeCompress_sub,Complex.ofReal_one,one_smul,typeCompress_one,←typeCompress_pt] at h1
  change (typeProj t-pt Y).PosSemidef at h1
  have h2:((1:Op (WordPair m N))-typeProj t).PosSemidef:=by
    simpa using (typeProj_subset_complement ({t}:Finset (CT m N)))
  have hy:=h2.add h1
  have he:((1:Op (WordPair m N))-typeProj t)+(typeProj t-pt Y)=1-pt Y:=by abel
  rw[he] at hy
  have hp1:=psd_pairing h hP
  rw[pairing_sub_left,←pairing_pt Y σ,pairing_pt W (pt σ),pt_pt] at hp1
  have hp2:=psd_pairing hy hσ.1
  rw[pairing_sub_left,pairing_one_left,trR_density hσ] at hp2
  have hW:pairing W σ≤1:=by linarith
  have hL:0<L:=lt_of_lt_of_le zero_lt_one (typeRowValue_ge_one (ones m) (ones_nonneg m) t)
  unfold normalizedTypeEffect
  rw[pairing_smul_left]
  change (1/L)*pairing W σ≤1/L
  exact mul_le_of_le_one_right (div_nonneg zero_le_one hL.le) hW

/-- Vandermonde identity for the actual type row count. -/
theorem flipPolynomial_one (k l:ℕ):
    flipPolynomial k l 1=((k+l).choose k:ℝ):=by
  unfold flipPolynomial
  simp only[one_pow,mul_one]
  have h:(k+l).choose k=∑j∈range (k+1),k.choose j*l.choose j:=by
    rw[add_comm k l,Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro j hj
    have hle:j≤k:=by have hh:=mem_range.mp hj;omega
    simp only[Prod.fst,Prod.snd]
    rw[Nat.choose_symm hle]
    ring
  rw[h,Nat.cast_sum]
  simp only[Nat.cast_mul]
  apply sum_subset
  · intro j hj
    rw[mem_range] at *
    omega
  · intro j hj hnot
    have hk:j≤k:=by have hh:=mem_range.mp hj;omega
    have hl:l<j:=by
      have hn:¬j<min k l+1:=by simpa[mem_range] using hnot
      omega
    rw[Nat.choose_eq_zero_of_lt hl,Nat.cast_zero,mul_zero]

theorem cost_row_count (t:CT m N):
    typeRowValue (ones m) t=∏i:Fin m,(((t.1 i).val+(t.2 i).val).choose (t.1 i).val:ℝ):=by
  unfold typeRowValue
  apply prod_congr rfl
  intro i _
  exact flipPolynomial_one _ _

#print axioms type_cost_overlap
#print axioms cost_row_count
end
end Cross
end General
end PlatypusPPT
