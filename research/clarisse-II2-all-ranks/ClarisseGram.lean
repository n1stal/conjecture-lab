module
public import ClarisseBudgetSum

@[expose] public section
open Finset Matrix
open scoped BigOperators
namespace ClarisseK2
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
variable {I:Type*}[Fintype I][DecidableEq I]

/-- The real correlation matrix used for at most nine active amplitudes. -/
def corrMatrix (q c:ℝ)(x:I→ℝ):Matrix I I ℝ:=fun i j=>
  (if i=j then 2-c*(capRatio q c (x i))^2 else 0)+
    c*capRatio q c (x i)*capRatio q c (x j)-1

theorem corrMatrix_diag (q c:ℝ)(x:I→ℝ)(i:I):corrMatrix q c x i i=1:=by
  simp [corrMatrix];ring
theorem corrMatrix_hermitian (q c:ℝ)(x:I→ℝ):(corrMatrix q c x).IsHermitian:=by
  apply Matrix.IsHermitian.ext
  intro i j
  by_cases h:i=j
  · subst j;simp
  · simp [corrMatrix,h,(Ne.symm h),mul_comm,mul_left_comm,mul_assoc]
theorem corrMatrix_cap {q c:ℝ}{a:I→ℝ}(hq:0<q)(hc:0<c)(ha:∀i,0<a i)
    {i j:I}(hne:i≠j):
    a i*a j*corrMatrix q c (fun i=>a i^2) i j≤q-a i*a j:=by
  let t: I→ℝ:=fun i=>capRatio q c (a i^2)
  have t0(k:I):0≤t k:=capRatio_nonneg hq hc (sq_pos_of_pos (ha k))
  have e(k:I):c*(a k)^2*(t k)^2≤q:=by
    have h:=capRatio_sq_le hq hc (sq_pos_of_pos (ha k))
    change (t k)^2≤q/(c*(a k)^2) at h
    have h':(t k)^2*(c*(a k)^2)≤q:=(le_div_iff₀ (mul_pos hc (sq_pos_of_pos (ha k)))).1 h
    nlinarith only [h']
  have hs:(c*a i*a j*t i*t j)^2≤q^2:=by
    have h:=mul_le_mul (e i) (e j) (by positivity :0≤c*(a j)^2*(t j)^2) hq.le
    nlinarith only [h]
  have hr:c*a i*a j*t i*t j≤q:=le_of_sq_le_sq hs hq.le
  unfold corrMatrix
  rw [ite_eq_right hne,zero_add]
  change a i*a j*(c*t i*t j-1)≤q-a i*a j
  nlinarith only [hr]

theorem corrMatrix_quadratic (q c:ℝ)(x y:I→ℝ):
    star y ⬝ᵥ (corrMatrix q c x).mulVec y=
      (∑i,(2-c*(capRatio q c (x i))^2)*(y i)^2)+
      c*(∑i,capRatio q c (x i)*y i)^2-(∑i,y i)^2:=by
  classical
  let t:I→ℝ:=fun i=>capRatio q c (x i)
  let d:I→ℝ:=fun i=>2-c*(t i)^2
  have e(i:I):(corrMatrix q c x).mulVec y i=
      d i*y i+c*t i*(∑j,t j*y j)-(∑j,y j):=by
    change (∑j,((if i=j then d i else 0)+c*t i*t j-1)*y j)=_
    simp_rw [sub_mul,add_mul,one_mul,sum_sub_distrib,sum_add_distrib,ite_mul,zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [mem_univ,ite_true]
    congr 1
    rw [mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    ring
  change (∑i,star (y i)*((corrMatrix q c x).mulVec y i))=_
  simp only [star_trivial,e]
  change (∑i,y i*(d i*y i+c*t i*(∑j,t j*y j)-(∑j,y j)))=
      (∑i,d i*(y i)^2)+c*(∑i,t i*y i)^2-(∑i,y i)^2
  simp_rw [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  have h1:(∑i,y i*(d i*y i))=∑i,d i*(y i)^2:=by
    apply sum_congr rfl;intro i _;ring
  have h2:(∑i,y i*(c*t i*(∑j,t j*y j)))=c*(∑i,t i*y i)^2:=by
    calc
      _=∑i,(t i*y i)*(c*(∑j,t j*y j)):=by
        apply sum_congr rfl;intro i _;ring
      _=(∑i,t i*y i)*(c*(∑j,t j*y j)):=by rw [sum_mul]
      _=_:=by ring
  have h3:(∑i,y i*(∑j,y j))=(∑i,y i)^2:=by rw [pow_two,sum_mul]
  rw [h1,h2,h3]

theorem corrMatrix_psd {q c:ℝ}{x:I→ℝ}(hq:0<q)(hc:1<c)(hc2:c≤2)
    (hx:∀i,0<x i)(hb:∑i,capBudget q c (x i)≤1):
    (corrMatrix q c x).PosSemidef:=by
  classical
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (corrMatrix_hermitian q c x)
  intro y
  rw [corrMatrix_quadratic]
  let t:I→ℝ:=fun i=>capRatio q c (x i)
  let d:I→ℝ:=fun i=>2-c*(t i)^2
  have cp:0<c:=by linarith
  have c1:0<c-1:=by linarith
  have t0(i:I):0≤t i:=capRatio_nonneg hq cp (hx i)
  have t1(i:I):t i≤1:=capRatio_le_one _ _ _
  have ts(i:I):(t i)^2≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr (t1 i)) (show 0≤1+t i by linarith [t0 i])]
  have d0(i:I):0≤d i:=by
    dsimp [d]
    nlinarith [mul_nonneg cp.le (sub_nonneg.mpr (ts i))]
  have dz(i:I)(h:d i=0):t i=1:=by
    by_contra hn
    have ht:t i<1:=lt_of_le_of_ne (t1 i) hn
    have hp:0<c*((1-t i)*(1+t i)):=mul_pos cp (mul_pos (by linarith) (by linarith [t0 i]))
    dsimp [d] at h
    nlinarith
  let f:I→ℝ:=fun i=>Real.sqrt (d i)*y i
  let g:I→ℝ:=fun i=>(1-t i)/Real.sqrt (d i)
  have fg(i:I):f i*g i=(1-t i)*y i:=by
    by_cases h:d i=0
    · simp [f,g,h,dz i h]
    have hp:0<Real.sqrt (d i):=Real.sqrt_pos_of_pos (lt_of_le_of_ne (d0 i) (Ne.symm h))
    dsimp [f,g]
    field_simp [ne_of_gt hp]
  have fs(i:I):(f i)^2=d i*(y i)^2:=by simp [f,mul_pow,Real.sq_sqrt (d0 i)]
  have gs(i:I):capBudget q c (x i)=c/(c-1)*(g i)^2:=by
    by_cases h:d i=0
    · simp [capBudget,g,t,dz i h,h]
    have hp:0<d i:=lt_of_le_of_ne (d0 i) (Ne.symm h)
    have hsp:0<Real.sqrt (d i):=Real.sqrt_pos_of_pos hp
    change c*(1-t i)^2/((c-1)*d i)=c/(c-1)*((1-t i)/Real.sqrt (d i))^2
    rw [div_pow,Real.sq_sqrt (d0 i)]
    field_simp [ne_of_gt c1,ne_of_gt hp]
  have gb:(∑i,(g i)^2)≤(c-1)/c:=by
    simp_rw [gs] at hb
    rw [←mul_sum] at hb
    have he: (c/(c-1))*(∑i,(g i)^2)≤1:=hb
    apply (le_div_iff₀ cp).2
    have hh: c*(∑i,(g i)^2)≤c-1:=by
      rw [div_mul_eq_mul_div] at he
      have h' := (div_le_one c1).1 he
      exact h'
    nlinarith only [hh]
  have cs:=Finset.sum_mul_sq_le_sq_mul_sq univ f g
  simp_rw [fg,fs] at cs
  have hd:(∑i,d i*(y i)^2)≥0:=sum_nonneg fun i _=>mul_nonneg (d0 i) (sq_nonneg _)
  have he:(∑i,(1-t i)*y i)^2≤(∑i,d i*(y i)^2)*((c-1)/c):=
    cs.trans (mul_le_mul_of_nonneg_left gb hd)
  have hmul:c*(∑i,(1-t i)*y i)^2≤(c-1)*(∑i,d i*(y i)^2):=by
    have h:=mul_le_mul_of_nonneg_left he cp.le
    have e:c*((∑i,d i*(y i)^2)*((c-1)/c))=(c-1)*(∑i,d i*(y i)^2):=by field_simp [ne_of_gt cp]
    rwa [e] at h
  have es:(∑i,(1-t i)*y i)=(∑i,y i)-(∑i,t i*y i):=by simp [sub_mul,sum_sub_distrib]
  rw [es] at hmul
  change 0≤(∑i,d i*(y i)^2)+c*(∑i,t i*y i)^2-(∑i,y i)^2
  have hn:0≤(c*(∑i,t i*y i)-(∑i,y i))^2:=sq_nonneg _
  have final:0≤(c-1)*((∑i,d i*(y i)^2)+c*(∑i,t i*y i)^2-(∑i,y i)^2):=by nlinarith only [hmul,hn]
  exact nonneg_of_mul_nonneg_right final c1

#print axioms corrMatrix_psd
#print axioms corrMatrix_cap
end
end ClarisseK2

