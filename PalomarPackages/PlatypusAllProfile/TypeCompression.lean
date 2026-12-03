module
public import TypeCombinatorics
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

def wordCount (w:Word m N):Count m N:=fun i=>
  ⟨(univ.filter (fun s:Fin N=>w s=some i)).card,
    Nat.lt_succ_of_le (by
      have h:(univ.filter (fun s:Fin N=>w s=some i)).card≤(univ:Finset (Fin N)).card:=
        card_le_card (filter_subset _ _)
      simpa using h)⟩
def wordType (p:WordPair m N):CT m N:=(wordCount p.1,wordCount p.2)

def typeProj (t:CT m N):Op (WordPair m N):=
  diagonal (fun p=>if wordType p=t then 1 else 0)

def typeCompress (t:CT m N) (X:Op (WordPair m N)):Op (WordPair m N):=
  typeProj t*X*typeProj t

theorem typeProj_psd (t:CT m N):(typeProj t).PosSemidef:=by
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro p;split_ifs <;> simp

theorem typeProj_herm (t:CT m N):(typeProj t)ᴴ=typeProj t:=(typeProj_psd t).isHermitian.eq

theorem typeProject_apply (t:CT m N) (X:Op (WordPair m N)) (p q:WordPair m N):
    typeCompress t X p q=if wordType p=t∧wordType q=t then X p q else 0:=by
  unfold typeCompress typeProj
  rw[Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h:wordType p=t <;> by_cases h':wordType q=t <;> simp[h,h']

theorem typeCompress_psd (t:CT m N){X:Op (WordPair m N)}(h:X.PosSemidef):
    (typeCompress t X).PosSemidef:=by
  unfold typeCompress
  simpa[typeProj_herm] using h.conjTranspose_mul_mul_same (typeProj t)

theorem typeCompress_add (t:CT m N) (X Y:Op (WordPair m N)):
    typeCompress t (X+Y)=typeCompress t X+typeCompress t Y:=by
  ext p q;simp[typeProject_apply] <;> split_ifs <;> simp
theorem typeCompress_sub (t:CT m N) (X Y:Op (WordPair m N)):
    typeCompress t (X-Y)=typeCompress t X-typeCompress t Y:=by
  ext p q;simp[typeProject_apply] <;> split_ifs <;> simp
theorem typeCompress_smul (t:CT m N) (c:ℂ) (X:Op (WordPair m N)):
    typeCompress t (c • X)=c • typeCompress t X:=by
  ext p q;simp[typeProject_apply] <;> split_ifs <;> simp

theorem typeCompress_one (t:CT m N):typeCompress t (1:Op (WordPair m N))=typeProj t:=by
  ext p q
  by_cases h:p=q
  · subst q;simp[typeProject_apply,typeProj,Matrix.one_apply,Matrix.diagonal_apply]
  · simp[typeProject_apply,typeProj,Matrix.one_apply,Matrix.diagonal_apply,h]

theorem typeCompress_pt (t:CT m N) (X:Op (WordPair m N)):pt (typeCompress t X)=typeCompress t (pt X):=by
  ext ⟨p,r⟩ ⟨q,s⟩
  simp only[pt_apply,typeProject_apply]
  have he:(wordType (p,s)=t∧wordType (q,r)=t)↔(wordType (p,r)=t∧wordType (q,s)=t):=by
    rcases t with ⟨u,v⟩
    simp only[wordType,Prod.mk.injEq] <;> tauto
  by_cases h:wordType (p,s)=t∧wordType (q,r)=t
  · have h':wordType (p,r)=t∧wordType (q,s)=t:=he.mp h
    simp[h,h']
  · have h':¬(wordType (p,r)=t∧wordType (q,s)=t):=fun hh=>h (he.mpr hh)
    simp[h,h']

theorem typeProj_sum:∑t:CT m N,typeProj t=1:=by
  ext p q
  by_cases h:p=q
  · subst q;simp[typeProj,Matrix.sum_apply,Matrix.diagonal_apply,Matrix.one_apply]
  · simp[typeProj,Matrix.sum_apply,Matrix.diagonal_apply,Matrix.one_apply,h]

theorem typeProj_subset_complement (S:Finset (CT m N)):
    (1-∑t∈S,typeProj t).PosSemidef:=by
  rw[←typeProj_sum,←sum_sdiff S.subset_univ]
  have he:(∑t∈(univ:Finset (CT m N))\S,typeProj t)+(∑t∈S,typeProj t)-∑t∈S,typeProj t=
      ∑t∈(univ:Finset (CT m N))\S,typeProj t:=by abel
  rw[he]
  exact Matrix.posSemidef_sum _ (fun t _=>typeProj_psd t)

def typeMass (t:CT m N) (X:Op (WordPair m N)):ℝ:=trR (typeCompress t X)

theorem typeMass_nonneg (t:CT m N){X:Op (WordPair m N)}(h:X.PosSemidef):
    0≤typeMass t X:=psd_traceReal (typeCompress_psd t h)

theorem typeMass_diag (t:CT m N) (X:Op (WordPair m N)):
    typeMass t X=∑p∈univ.filter (fun p=>wordType p=t),(X p p).re:=by
  unfold typeMass trR Matrix.trace Matrix.diag
  rw[Complex.re_sum,sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases h:wordType p=t <;> simp[typeProject_apply,h]

theorem typeMass_sum (X:Op (WordPair m N)):∑t:CT m N,typeMass t X=trR X:=by
  simp_rw[typeMass_diag,sum_filter]
  rw[sum_comm]
  unfold trR Matrix.trace Matrix.diag
  rw[Complex.re_sum]
  apply sum_congr rfl
  intro p _
  simp

variable {I:Type}[Fintype I][DecidableEq I]

def realMatrix (d:I→I→ℝ):Op I:=fun i j=>(d i j:ℂ)

/-- Elementary graph-Laplacian identity: a real symmetric nonnegative
matrix with row sums bounded by L has L I-C positive semidefinite.
No irreducibility/permutation/spectral approximation assumption. -/
theorem row_psd_bound (d:I→I→ℝ) (hs:∀i j,d i j=d j i) (hn:∀i j,0≤d i j)
    (L:ℝ) (hL:∀i,∑j:I,d i j≤L):
    ((L:ℂ) • (1:Op I)-realMatrix d).PosSemidef:=by
  let D:Op I:=diagonal (fun i=>((L-∑j:I,d i j:ℝ):ℂ))
  let H (i j:I):Op I:=((d i j/2:ℝ):ℂ) • ketProj (evec i-evec j)
  have hD:D.PosSemidef:=Matrix.posSemidef_diagonal_iff.mpr (fun i=>Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hL i),by simp⟩)
  have hH:∀i j,(H i j).PosSemidef:=fun i j=>psd_smul_real (ketProj_psd _) (div_nonneg (hn i j) (by norm_num))
  have he:((L:ℂ) • (1:Op I)-realMatrix d)=D+∑i:I,∑j:I,H i j:=by
    ext p q
    change (L:ℂ)*(if p=q then 1 else 0)-(d p q:ℂ)=(D+∑i:I,∑j:I,H i j) p q
    unfold H D
    simp only[Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,
      proj_outer,outer_sub_l,outer_sub_r,outer_apply,Matrix.diagonal_apply,
      evec,Matrix.one_apply,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_ofNat]
    simp only[apply_ite conj,map_one,map_zero,mul_ite,ite_mul,mul_one,mul_zero,
      mul_sub,sub_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
    by_cases h:p=q
    · subst q
      have hr:∑j:I,(d j p:ℂ)=∑j:I,(d p j:ℂ):=sum_congr rfl fun j _=>by rw[hs]
      simp only[ite_true,mul_one,←Finset.sum_mul,hr]
      ring_nf
      have h1:(∑x:I,∑j:I,if p=x then (if p=x then (d x j:ℂ)*(1/2) else 0) else 0)=∑j:I,(d p j:ℂ)*(1/2):=by
        rw[Finset.sum_eq_single p]
        · simp
        · intro i _ hi;simp[Ne.symm hi]
        · simp
      have h2:(∑x:I,∑j:I,if p=x then (if p=j then (d x j:ℂ)*(1/2) else 0) else 0)=(d p p:ℂ)*(1/2):=by
        rw[Finset.sum_eq_single p]
        · simp only[ite_true]
          rw[Finset.sum_eq_single p]
          · simp
          · intro i _ hi;simp[Ne.symm hi]
          · simp
        · intro i _ hi;simp[Ne.symm hi]
        · simp
      rw[h1,h2,←Finset.sum_mul,←Finset.sum_mul,hr]
      ring
    · simp[h,Ne.symm h,hs] <;> ring
  rw[he]
  exact hD.add (Matrix.posSemidef_sum _ (fun i _=>Matrix.posSemidef_sum _ (fun j _=>hH i j)))

theorem pairing_entry_sum (X Y:Op I):pairing X Y=∑p:I,∑q:I,(X p q*Y q p).re:=by
  unfold pairing Matrix.trace Matrix.diag
  simp only[Matrix.mul_apply,Complex.re_sum]

theorem pairing_finset_left {S:Type}(F:Finset S) (X:S→Op I) (Y:Op I):
    pairing (∑s∈F,X s) Y=∑s∈F,pairing (X s) Y:=by
  unfold pairing
  rw[Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]

/-- A family of positive separately normalized type effects may be
combined into one PPT distillation effect because the projections are
local and orthogonal, rather than losing a factor equal to the number of
types. -/
theorem combine_type_effects (S:Finset (CT m N)) (W:CT m N→Op (WordPair m N)){c:ℝ}(hc:0≤c)
    (hW:∀t∈S,(W t).PosSemidef∧(typeProj t-W t).PosSemidef)
    (hPT:∀t∈S,((c:ℂ) • typeProj t-pt (W t)).PosSemidef∧((c:ℂ) • typeProj t+pt (W t)).PosSemidef):
    effect (∑t∈S,W t)∧bounded (pt (∑t∈S,W t)) c:=by
  have hcomp:=typeProj_subset_complement S
  have hsmall:=Matrix.posSemidef_sum S (fun t ht=>(hW t ht).2)
  have hminus:=Matrix.posSemidef_sum S (fun t ht=>(hPT t ht).1)
  have hplus:=Matrix.posSemidef_sum S (fun t ht=>(hPT t ht).2)
  refine ⟨⟨Matrix.posSemidef_sum S (fun t ht=>(hW t ht).1),?_⟩,?_⟩
  · have he:(1-∑t∈S,W t)=(1-∑t∈S,typeProj t)+∑t∈S,(typeProj t-W t):=by rw[sum_sub_distrib];abel
    rw[he];exact hcomp.add hsmall
  · have hcc:=psd_smul_real hcomp hc
    have hsum:pt (∑t∈S,W t)=∑t∈S,pt (W t):=by ext p q;simp[Matrix.sum_apply]
    rw[hsum]
    constructor
    · convert hcc.add hminus using 1
      rw[sum_sub_distrib,smul_sub,Finset.smul_sum]
      abel
    · convert hcc.add hplus using 1
      rw[sum_add_distrib,smul_sub,Finset.smul_sum]
      abel

#print axioms typeCompress_pt
#print axioms row_psd_bound
#print axioms combine_type_effects
end
end General
end PlatypusPPT
