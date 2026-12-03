module
public import NegProjection

@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexOrder ComplexConjugate
namespace AbsoluteNegativity
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1200000

def weightedVec(k m n:ℕ)(a b:ℂ):Fin m×Fin n→ℂ:=
  fun p=>if p.1.val=p.2.val then
    if p.1.val<k then a else if p.1.val=k then b else 0 else 0

theorem weighted_sum {k m n:ℕ}(hk:k<m)(hmn:m≤n)(a b:ℂ):
    (∑p,weightedVec k m n a b p)=(k:ℂ)*a+b:=by
  unfold weightedVec
  rw [show (∑p:Fin m×Fin n,if p.1.val=p.2.val then
       if p.1.val<k then a else if p.1.val=k then b else 0 else 0)=
      ∑i:Fin m,if i.val<k then a else if i.val=k then b else 0 from
      sum_diagonal_weight hmn (fun i=>if i.val<k then a else if i.val=k then b else 0)]
  have e(i:Fin m):(if i.val<k then a else if i.val=k then b else 0)=
      (if i.val<k then (1:ℂ) else 0)*a+(if i.val=k then b else 0):=by
    split_ifs <;> first | omega | simp
  simp_rw [e]
  rw [sum_add_distrib,←sum_mul,sum_lt_nat hk.le,sum_eq_nat hk b]

theorem test_weighted(k m n:ℕ):
    testVec k m n=weightedVec k m n 1 (testAmp k n):=by
  funext p
  unfold testVec weightedVec
  split_ifs <;> first | omega | rfl

theorem copy_weighted(k m n:ℕ):
    copyVec k m n=weightedVec k m n 1 1:=by
  funext p;unfold copyVec weightedVec
  split_ifs <;> first | omega | rfl

theorem weighted_mul(k m n:ℕ)(a b c d:ℂ)(p:Fin m×Fin n):
    weightedVec k m n a b p*weightedVec k m n c d p=
      weightedVec k m n (a*c) (b*d) p:=by
  unfold weightedVec;split_ifs<;>simp

theorem test_star(k m n:ℕ)(p:Fin m×Fin n):
    conj (testVec k m n p)=testVec k m n p:=by
  unfold testVec;split_ifs<;>simp

theorem noise_test_zero(k m n:ℕ)(p:Fin m×Fin n):
    noiseDiag k m n p*testVec k m n p=0:=by
  unfold noiseDiag testVec
  split_ifs <;> first | omega | simp

theorem copy_test_dot {k m n:ℕ}(hk:k<m)(hmn:m≤n):
    star (copyVec k m n) ⬝ᵥ testVec k m n=(k:ℂ)+(testAmp k n:ℂ):=by
  unfold dotProduct
  simp_rw [Pi.star_apply,star_def,copy_star,copy_weighted,test_weighted,weighted_mul,one_mul]
  simpa using weighted_sum (m:=m) (n:=n) hk hmn 1 (testAmp k n)

theorem test_copy_dot {k m n:ℕ}(hk:k<m)(hmn:m≤n):
    star (testVec k m n) ⬝ᵥ copyVec k m n=(k:ℂ)+(testAmp k n:ℂ):=by
  unfold dotProduct
  simp_rw [Pi.star_apply,star_def,test_star,copy_weighted,test_weighted,weighted_mul,mul_one]
  simpa using weighted_sum (m:=m) (n:=n) hk hmn 1 (testAmp k n)

theorem test_mass {k m n:ℕ}(hk:k<m)(hmn:m≤n):
    quadratic (1:Bipartite (Fin m) (Fin n)) (testVec k m n)=
      (k:ℝ)+(testAmp k n)^2:=by
  unfold quadratic
  simp only [one_mulVec,dotProduct,Complex.re_sum]
  simp_rw [Pi.star_apply,star_def,test_star,test_weighted,weighted_mul,one_mul]
  rw [←Complex.re_sum,weighted_sum hk hmn]
  simp [Complex.mul_re,pow_two]

theorem quad_add {J:Type*}[Fintype J](X Y:Matrix J J ℂ)(v:J→ℂ):
    quadratic (X+Y) v=quadratic X v+quadratic Y v:=by
  simp [quadratic,Matrix.add_mulVec,dotProduct_add,Complex.add_re]

theorem quad_sub {J:Type*}[Fintype J](X Y:Matrix J J ℂ)(v:J→ℂ):
    quadratic (X-Y) v=quadratic X v-quadratic Y v:=by
  simp [quadratic,Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re]

theorem quad_smul {J:Type*}[Fintype J](c:ℝ)(X:Matrix J J ℂ)(v:J→ℂ):
    quadratic (c • X) v=c*quadratic X v:=by
  simp [quadratic,Matrix.smul_mulVec,dotProduct_smul,Complex.smul_re]

theorem raw_quadratic {k m n:ℕ}(hk:k<m)(hmn:m≤n):
    quadratic (raw k m n) (testVec k m n)=
      ((k:ℝ)+testAmp k n)^2/((k:ℝ)+1):=by
  have qzero:noiseProj k m n *ᵥ testVec k m n=0:=by
    funext p;rw [noiseProj,mulVec_diagonal]
    exact noise_test_zero k m n p
  rw [raw,quad_add,pureProj,quad_smul]
  unfold quadratic
  rw [qzero,dotProduct_zero,Complex.zero_re,add_zero,vecMulVec_mulVec,dotProduct_smul,
    copy_test_dot hk hmn,test_copy_dot hk hmn]
  simp [MulOpposite.smul_eq_mul_unop,Complex.mul_re,pow_two,div_eq_mul_inv,mul_comm]
  left
  ring

theorem copy_row_pair {k m n:ℕ}(hmn:m≤n)(i j:Fin m):
    (∑b:Fin n,copyVec k m n (i,b)*copyVec k m n (j,b))=
      if i=j∧i.val≤k then 1 else 0:=by
  by_cases e:i=j
  · subst j
    simp_rw [copy_square]
    by_cases h:i.val≤k
    · simp only [copyVec,h,and_true,eq_self,true_and,ite_true]
      exact row_match_sum hmn i 1
    · simp [copyVec,h]
  · simp only [e,false_and,ite_false]
    apply sum_eq_zero;intro b _
    change (if i.val=b.val∧i.val≤k then (1:ℂ) else 0)*
      (if j.val=b.val∧j.val≤k then 1 else 0)=0
    by_cases hi:i.val=b.val∧i.val≤k
    · have hj:¬(j.val=b.val∧j.val≤k):=by
        intro hj;apply e;apply Fin.ext;exact hi.1.trans hj.1.symm
      simp [hi,hj]
    · simp [hi]

theorem trace_pure (k m n:ℕ)(hmn:m≤n):
    partialTraceB (pureProj k m n)=
      diagonal (fun i:Fin m=>if i.val≤k then ((1/((k:ℝ)+1):ℝ):ℂ) else 0):=by
  ext i j
  unfold partialTraceB pureProj
  simp only [Matrix.smul_apply,vecMulVec_apply,Pi.star_apply,star_def,copy_star,
    Complex.real_smul,←mul_sum,copy_row_pair hmn,diagonal_apply]
  split_ifs <;> first | omega | simp_all

theorem trace_noise (k m n:ℕ)(hk:k<m)(hmn:m≤n):
    partialTraceB (noiseProj k m n)=
      diagonal (fun i:Fin m=>(n:ℂ)*(if k ≤ i.val then 1 else 0)-
        (if i.val=k then 1 else 0)):=by
  ext i j;unfold partialTraceB noiseProj
  by_cases e:i=j
  · subst j
    simp only [diagonal_apply,eq_self,ite_true]
    simp_rw [noise_split]
    rw [sum_sub_distrib]
    congr 1
    · by_cases h:k ≤ i.val <;> simp [h]
    · by_cases h:i.val=k
      · simp only [h,true_and,ite_true]
        exact sum_eq_nat (lt_of_lt_of_le hk hmn) 1
      · simp [h]
  · have ep(b:Fin n):(i,b)≠(j,b):=by intro h;exact e (congrArg Prod.fst h)
    simp [diagonal_apply,e,ep]

def marginalDiag(k m n:ℕ)(i:Fin m):ℂ:=
  (if i.val≤k then ((1/((k:ℝ)+1):ℝ):ℂ) else 0)+
  ((n:ℂ)*(if k ≤ i.val then 1 else 0)-(if i.val=k then 1 else 0))

theorem trace_raw {k m n:ℕ}(hk:k<m)(hmn:m≤n):
    partialTraceB (raw k m n)=diagonal (marginalDiag k m n):=by
  have e(X Y:Bipartite (Fin m) (Fin n)):
      partialTraceB (X+Y)=partialTraceB X+partialTraceB Y:=by
    ext i j;simp [partialTraceB,Finset.sum_add_distrib]
  rw [raw,e,trace_pure k m n hmn,trace_noise k m n hk hmn]
  ext i j
  by_cases h:i=j <;> simp [diagonal_apply,marginalDiag,h]

theorem marginal_lift {k m n:ℕ}(hk:k<m)(hmn:m≤n):
    Matrix.of (fun (p q:Fin m×Fin n)=>
      if p.2=q.2 then partialTraceB (raw k m n) p.1 q.1 else 0)=
      diagonal (fun p:Fin m×Fin n=>marginalDiag k m n p.1):=by
  rw [trace_raw hk hmn]
  ext p q
  simp only [Matrix.of_apply,diagonal_apply]
  by_cases e:p=q
  · subst q;simp
  · have ne:¬(p.1=q.1∧p.2=q.2):=by intro h;exact e (Prod.ext h.1 h.2)
    split_ifs <;> simp_all

theorem lift_quadratic {k m n:ℕ}(hk:k<m)(hmn:m≤n):
    quadratic (diagonal (fun p:Fin m×Fin n=>marginalDiag k m n p.1)) (testVec k m n)=
      (k:ℝ)/((k:ℝ)+1)+((n:ℝ)-1+1/((k:ℝ)+1))*(testAmp k n)^2:=by
  unfold quadratic dotProduct
  simp_rw [mulVec_diagonal,Pi.star_apply,star_def,test_star]
  have e(p:Fin m×Fin n):
      testVec k m n p*(marginalDiag k m n p.1*testVec k m n p)=
      weightedVec k m n ((1/((k:ℝ)+1):ℝ):ℂ)
        (((n:ℂ)-1+((1/((k:ℝ)+1):ℝ):ℂ))*(testAmp k n:ℂ)^2) p:=by
    unfold testVec weightedVec marginalDiag
    split_ifs <;> first | omega | simp <;> ring
  simp_rw [e]
  rw [weighted_sum hk hmn,←Complex.ofReal_pow]
  simp only [Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.natCast_re,
    Complex.natCast_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,sub_zero,add_zero]
  push_cast
  ring

theorem reduction_smul {A B:Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]
    (k:ℕ)(c:ℝ)(X:Bipartite A B):reduction k (c • X)=c • reduction k X:=by
  have tr:partialTraceB (c • X)=c • partialTraceB X:=by
    ext i j;simp [partialTraceB,Finset.smul_sum]
  unfold reduction
  rw [tr,smul_sub]
  ext p q
  simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.of_apply,smul_smul]
  split_ifs<;>simp [mul_comm]

theorem raw_reduction_quadratic {k m n:ℕ}(hk:k<m)(hmn:m≤n)(kp:0<k):
    quadratic (reduction k (raw k m n)) (testVec k m n)=
      -2*testAmp k n/((k:ℝ)+1)+
        ((n:ℝ)-1+((k:ℝ)-1)/((k:ℝ)*((k:ℝ)+1)))*(testAmp k n)^2:=by
  unfold reduction
  rw [quad_sub,marginal_lift hk hmn,lift_quadratic hk hmn,quad_smul,raw_quadratic hk hmn]
  have kp':0<(k:ℝ):=by exact_mod_cast kp
  field_simp
  ring

theorem raw_reduction_negative {k m n:ℕ}(hk:k<m)(hmn:m≤n)(kp:0<k):
    quadratic (reduction k (raw k m n)) (testVec k m n)< -testAmp k n/((k:ℝ)+1):=by
  rw [raw_reduction_quadratic hk hmn kp]
  let t:=testAmp k n
  have np:0<(n:ℝ):=by exact_mod_cast (by omega:0<n)
  have kp':0<(k:ℝ):=by exact_mod_cast kp
  have tp:0<t:=by unfold t testAmp;positivity
  have te:(n:ℝ)*t^2=t/((k:ℝ)+1):=by
    unfold t testAmp;field_simp
  have hcoef:((n:ℝ)-1+((k:ℝ)-1)/((k:ℝ)*((k:ℝ)+1)))<(n:ℝ):=by
    apply (lt_of_sub_pos ?_)
    have pp:0<(k:ℝ)*((k:ℝ)+1):=by positivity
    have h:((k:ℝ)-1)/((k:ℝ)*((k:ℝ)+1))<1:=by
      apply (div_lt_iff₀ pp).2
      nlinarith [sq_nonneg (k:ℝ)]
    linarith
  have h:=mul_lt_mul_of_pos_right hcoef (sq_pos_of_pos tp)
  change -2*t/((k:ℝ)+1)+
    ((n:ℝ)-1+((k:ℝ)-1)/((k:ℝ)*((k:ℝ)+1)))*t^2< -t/((k:ℝ)+1)
  calc
    _ < -2*t/((k:ℝ)+1)+(n:ℝ)*t^2:=by simpa [add_comm] using add_lt_add_left h (-2*t/((k:ℝ)+1))
    _ = -t/((k:ℝ)+1):=by rw [te];ring

theorem state_reduction_negative {k m n:ℕ}(hk:k<m)(hmn:m≤n)(kp:0<k):
    ¬(reduction k (state k m n)).PosSemidef:=by
  intro h
  have q:=h.re_dotProduct_nonneg (testVec k m n)
  change 0≤quadratic (reduction k (state k m n)) (testVec k m n) at q
  rw [state,reduction_smul,quad_smul] at q
  have np:0<(n:ℝ):=by exact_mod_cast (by omega:0<n)
  have mp:0<((m-k:ℕ):ℝ):=by exact_mod_cast (Nat.sub_pos_of_lt hk)
  have hp:0<(1/((n:ℝ)*((m-k:ℕ):ℝ))):=by positivity
  have hneg:=raw_reduction_negative hk hmn kp
  have tp:0<testAmp k n:=by unfold testAmp;positivity
  have hneg':quadratic (reduction k (raw k m n)) (testVec k m n)<0:=
    hneg.trans (div_neg_of_neg_of_pos (neg_neg_of_pos tp) (by positivity))
  exact (not_lt_of_ge q) (mul_neg_of_pos_of_neg hp hneg')

#print axioms raw_reduction_negative
#print axioms state_reduction_negative
end
end AbsoluteNegativity
