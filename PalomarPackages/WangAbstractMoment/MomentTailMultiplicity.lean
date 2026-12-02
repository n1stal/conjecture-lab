module
public import MomentActualProfile

@[expose] public section
open Polynomial Set MeasureTheory Filter Finset
open scoped BigOperators
namespace WangMomentSharp
variable {I:Type*} [Fintype I]

noncomputable def multiplicity (v:I→ℝ)(y:ℕ→ℝ)(j:ℕ):ℕ := by
  classical
  exact (univ.filter fun i=> (v i)^2=y j).card

theorem step_jump_rep (v:I→ℝ)(y:ℕ→ℝ)(k:ℕ)(j:ℕ)(hj:j<k)
    (hy0:∀i<k,0<y i)(hs:∀ i l,i < l → l < k → y i < y l)
    (r:ℝ)(hr:∀i,(v i)^2=y j → v i=r):
    stepLevel v y j-stepLevel v y (j+1)=
      (multiplicity v y j:ℤ)*intSign r:=by
  classical
  rw [stepLevel_jump v y k j hj hy0 hs]
  have hsum:(∑ i,if (v i)^2=y j then intSign (v i) else 0)=
      ∑ i,if (v i)^2=y j then intSign r else 0:=by
    apply Finset.sum_congr rfl
    intro i hi
    split
    · rename_i hh; rw [hr i hh]
    · rfl
  rw [hsum,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,multiplicity]

theorem multiplicity_ge_two (v:I→ℝ)(i0:I)(a:ℝ)(y:ℕ→ℝ)(k:ℕ)(hk:1≤k)
    (htop:v i0=a)(ha:0<a)(hy0:∀i<k,0<y i)(hy:∀i<k,y i<a^2)
    (hcls:∀i≠i0,v i=0∨∃l<k,(v i)^2=y l)
    (hs:∀ i j,i < j → j < k → y i < y j)
    (hm:∀ j,1≤j→j≤k→∑ i,(v i)^(2*j+1)=0)
    (r:ℕ→ℝ)(hr:∀j<k,∀i,(v i)^2=y j → v i=r j):
    ∀j<k,2≤multiplicity v y j:=by
  let P:=actualTailProfile v i0 a y k htop ha hy0 hy hcls hs
  have hAlt:∀j<k,stepLevel v y j*stepLevel v y (j+1)<0:=(profile_alternating v k P hk hm).2
  intro j hj
  have hjump:=step_jump_rep v y k j hj hy0 hs (r j) (hr j hj)
  have hcase:(0<stepLevel v y j ∧ stepLevel v y (j+1)<0)∨
      (stepLevel v y j<0 ∧ 0<stepLevel v y (j+1)):=mul_neg_iff.mp (hAlt j hj)
  have hbound:(2:ℤ)≤|stepLevel v y j-stepLevel v y (j+1)|:=by
    rcases hcase with h|h
    · rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_nonpos (by omega)]
      omega
  rw [hjump,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] at hbound
  have hs1:|intSign (r j)|=1:=by unfold intSign;split <;> norm_num
  rw [hs1,mul_one] at hbound
  exact_mod_cast hbound

theorem largest_residual_eq_one (v:I→ℝ)(i0:I)(a:ℝ)(y:ℕ→ℝ)(k:ℕ)(hk:1≤k)
    (htop:v i0=a)(ha:1<a)(hy0:∀i<k,0<y i)(hy:∀i<k,y i<a^2)
    (hcls:∀i≠i0,v i=0∨∃l<k,(v i)^2=y l)
    (hs:∀ i j,i < j → j < k → y i < y j)
    (hm:∀ j,1≤j→j≤k→∑ i,(v i)^(2*j+1)=0)
    (hmin:∀i,-1≤v i)(hminExists:∃i,v i= -1)
    (r:ℕ→ℝ)(hrsq:∀j<k,(r j)^2=y j)
    (hr:∀j<k,∀i,(v i)^2=y j → v i=r j)
    (hrex:∀j<k,∃i,(v i)^2=y j):
    y (k-1)=1 ∧ (∀j<k,y j≤1) ∧ (∀i≠i0,|v i|≤1):=by
  let P:=actualTailProfile v i0 a y k htop (by linarith) hy0 hy hcls hs
  have hAlt:∀j<k,stepLevel v y j*stepLevel v y (j+1)<0:=(profile_alternating v k P hk hm).2
  have ht:=level_at_top v i0 a y k htop (by linarith) hy hcls
  have hj:k-1<k:=by omega
  have hks:k-1+1=k:=by omega
  have hLast:=hAlt (k-1) hj
  rw [hks,ht,mul_one] at hLast
  have hjump:=step_jump_rep v y k (k-1) hj hy0 hs (r (k-1)) (hr _ hj)
  rw [hks,ht] at hjump
  have hrneg:r (k-1)<0:=by
    by_contra h
    have hs1:intSign (r (k-1))=1:=by unfold intSign;rw [ite_eq_left (le_of_not_gt h)]
    rw [hs1,mul_one] at hjump
    omega
  obtain ⟨ii,hii⟩:=hrex (k-1) hj
  have hminr:-1≤r (k-1):=by rw [←hr _ hj ii hii];exact hmin ii
  have hyl:y (k-1)≤1:=by
    rw [←hrsq _ hj]
    nlinarith [mul_nonneg (show 0≤r (k-1)+1 by linarith) (show 0≤1-r (k-1) by linarith)]
  obtain ⟨jj,hjj⟩:=hminExists
  have hne:jj≠i0:=by intro he;subst jj;linarith
  rcases hcls jj hne with hh|⟨l,hl,hle⟩
  · linarith
  · rw [hjj] at hle
    have h1l:y l=1:=by nlinarith
    have hl' : y l≤y (k-1):=by
      by_cases he:l=k-1
      · simp[he]
      · exact (hs l (k-1) (by omega) hj).le
    have hyLast:y (k-1)=1:=by linarith
    have hall (j:ℕ) (hj':j<k):y j≤1:=by
      by_cases he:j=k-1
      · simp[he,hyLast]
      · exact (hs j (k-1) (by omega) hj).le.trans hyl
    refine ⟨hyLast,hall,?_⟩
    intro i hi
    rcases hcls i hi with h|⟨j,hj',he⟩
    · simp[h]
    · have hp:(v i)^2≤1:=by rw[he];exact hall j hj'
      exact abs_le.mpr (by constructor <;> nlinarith)

#print axioms multiplicity_ge_two
#print axioms largest_residual_eq_one
end WangMomentSharp
