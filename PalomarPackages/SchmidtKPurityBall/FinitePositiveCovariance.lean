module
public import FiniteHomogeneousMoments
public import SNkComplete

@[expose] public section
open Finset Complex Matrix PPTBoundary
open scoped BigOperators ComplexConjugate ComplexOrder
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1100000
abbrev HoloExponent (n:ℕ):=Fin n→Fin 3

def holoDegree {n:ℕ}(a:HoloExponent n):ℕ:=∑i,(a i).val

def holoMono {n:ℕ}(a:HoloExponent n)(x:SampleTuple n):ℂ:=
  ∏i,(noise (x i))^(a i).val

def holoTupleWeight {n:ℕ}(a:HoloExponent n):ℝ:=∏i,holoWeight (a i)

theorem holo_family_orthogonal:OrthogonalFamily
    (fun a:Fin 3=>fun x:Fin 6×Fin 8=>(noise x)^a.val) holoWeight:=by
  intro a b
  have e:=noise_mixed_expect b.val a.val (by omega) (by omega)
  have h: (𝔼 x:Fin 6×Fin 8,conj ((noise x)^a.val)*(noise x)^b.val)=
      (𝔼 x:Fin 6×Fin 8,(noise x)^b.val*(conj (noise x))^a.val):=by
    apply Finset.expect_congr rfl
    intro x _
    rw [map_pow,mul_comm]
  rw [h,e]
  by_cases hab:a=b
  · subst b
    simp [holoWeight,Fin.ext_iff]
    split_ifs <;> norm_num
  · have hn:b.val≠a.val:=fun he=>hab (Fin.ext he.symm)
    simp [hn,hab]

theorem holoMono_orthogonal {n:ℕ}(a b:HoloExponent n):
    (𝔼 x,conj (holoMono a x)*holoMono b x)=if a=b then (holoTupleWeight a:ℂ) else 0:=
  tensor_family_orthogonal holo_family_orthogonal n a b

def tuplePairEquiv(n:ℕ):NoiseTuple n≃HoloExponent n×HoloExponent n where
  toFun a:=(fun i=>(a i).2,fun i=>(a i).1)
  invFun p:=fun i=>(p.2 i,p.1 i)
  left_inv a:=by
    funext i
    change ((a i).1,(a i).2)=a i
    exact Prod.eta _
  right_inv p:=by cases p;rfl

theorem tupleDegree_pair {n:ℕ}(a b:HoloExponent n):
    tupleDegree ((tuplePairEquiv n).symm (a,b))=holoDegree a+holoDegree b:=by
  unfold tupleDegree holoDegree
  change (∑i,((b i).val+(a i).val))=_
  rw [Finset.sum_add_distrib,add_comm]

theorem tupleMonoWeight_pair {n:ℕ}(a b:HoloExponent n):
    tupleMonoWeight ((tuplePairEquiv n).symm (a,b))=
      holoTupleWeight a*holoTupleWeight b:=by
  unfold tupleMonoWeight holoTupleWeight
  change (∏i,holoWeight (b i)*holoWeight (a i))=_
  rw [Finset.prod_mul_distrib,mul_comm]

theorem monoTensor_pair {n:ℕ}(a b:HoloExponent n)(x:SampleTuple n):
    monoTensor ((tuplePairEquiv n).symm (a,b)) x=
      conj (holoMono a x)*holoMono b x:=by
  unfold monoTensor holoMono
  rw [map_prod,←Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  change (noise (x i))^(b i).val*(conj (noise (x i)))^(a i).val=_
  rw [map_pow,mul_comm]

variable {K:Type*}[Fintype K][DecidableEq K]

def holoEval {n:ℕ}(c:HoloExponent n→K→ℂ)(x:SampleTuple n):K→ℂ:=
  ∑a,holoMono a x •c a

def covariance {Ω:Type*}[Fintype Ω](z:Ω→K→ℂ):Matrix K K ℂ:=
  fun i j=>𝔼 x,z x i*conj (z x j)

def holoCov {n:ℕ}(c:HoloExponent n→K→ℂ):Matrix K K ℂ:=
  ∑a,holoTupleWeight a •dyad (c a) (c a)

theorem holoCov_actual {n:ℕ}(c:HoloExponent n→K→ℂ):
    covariance (holoEval c)=holoCov c:=by
  ext i j
  unfold covariance holoCov holoEval
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,
    Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,dyad,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def]
  rw [expect_sum_swap_complex]
  have e(a:HoloExponent n):
      (𝔼 x,∑b,(holoMono b x*c b i)*(conj (holoMono a x)*conj (c a j)))=
      ∑b,c b i*conj (c a j)*(𝔼 x,conj (holoMono a x)*holoMono b x):=by
    rw [expect_sum_swap_complex]
    apply sum_congr rfl
    intro b _
    rw [Finset.mul_expect]
    apply expect_congr rfl
    intro x _
    ring
  simp_rw [e,holoMono_orthogonal]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  apply sum_congr rfl
  intro a _
  ring

theorem ses_sum_left {J:Type*}(H:Matrix K K ℂ)(s:Finset J)(x:J→K→ℂ)(y:K→ℂ):
    ses H (∑j∈s,x j) y=∑j∈s,ses H (x j) y:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [ses]
  | insert i s hi ih=>simp [hi,ih,ses_addl]

theorem ses_sum_right {J:Type*}(H:Matrix K K ℂ)(s:Finset J)(x:K→ℂ)(y:J→K→ℂ):
    ses H x (∑j∈s,y j)=∑j∈s,ses H x (y j):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [ses]
  | insert i s hi ih=>simp [hi,ih,ses_addr]

def holoGramCoeff {n:ℕ}(H:Matrix K K ℂ)(c:HoloExponent n→K→ℂ)(a:NoiseTuple n):ℂ:=
  ses H (c ((tuplePairEquiv n a).1)) (c ((tuplePairEquiv n a).2))

theorem holo_ses_expand {n:ℕ}(H:Matrix K K ℂ)(c:HoloExponent n→K→ℂ)(x:SampleTuple n):
    ses H (holoEval c x) (holoEval c x)=
      ∑a,∑b,ses H (c a) (c b)*(conj (holoMono a x)*holoMono b x):=by
  unfold holoEval
  simp only [ses_sum_left,ses_sum_right,ses_smull,ses_smulr]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  ring

theorem holoGram_eval {n:ℕ}(H:Matrix K K ℂ)(c:HoloExponent n→K→ℂ)(x:SampleTuple n):
    ses H (holoEval c x) (holoEval c x)=familyEval monoTensor (holoGramCoeff H c) x:=by
  rw [holo_ses_expand]
  unfold familyEval
  rw [←Fintype.sum_prod_type (fun p:HoloExponent n×HoloExponent n=>
    ses H (c p.1) (c p.2)*(conj (holoMono p.1 x)*holoMono p.2 x))]
  apply Fintype.sum_equiv (tuplePairEquiv n).symm
  intro p
  rw [monoTensor_pair]
  simp only [holoGramCoeff,Equiv.apply_symm_apply]

theorem holoCov_trace {n:ℕ}(H:Matrix K K ℂ)(c:HoloExponent n→K→ℂ):
    (H*holoCov c).trace=∑a,(holoTupleWeight a:ℂ)*ses H (c a) (c a):=by
  unfold holoCov
  simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,QubitCollar.trace_mul_d,Complex.real_smul]

theorem holoGram_expect {n:ℕ}(H:Matrix K K ℂ)(c:HoloExponent n→K→ℂ):
    (𝔼 x,ses H (holoEval c x) (holoEval c x))=(H*holoCov c).trace:=by
  rw [holoCov_trace]
  simp_rw [holo_ses_expand,expect_sum_swap_complex,←Finset.mul_expect,holoMono_orthogonal,
    mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  apply sum_congr rfl
  intro a _
  ring

theorem trace_Hdyad_Hdyad (H:Matrix K K ℂ)(u v:K→ℂ):
    (H*dyad u u*H*dyad v v).trace=ses H u v*ses H v u:=by
  rw [QubitCollar.trace_mul_d]
  unfold ses
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,PPTBoundary.dyad_mulVec_eq,
    Matrix.mulVec_smul,dotProduct_smul]
  rfl

theorem holoCov_square_trace {n:ℕ}(H:Matrix K K ℂ)(hh:H.IsHermitian)(c:HoloExponent n→K→ℂ):
    (H*holoCov c*H*holoCov c).trace.re=
      ∑a,∑b,holoTupleWeight a*holoTupleWeight b*normSq (ses H (c a) (c b)):=by
  unfold holoCov
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_sum,
    Matrix.trace_smul,Complex.re_sum,Complex.smul_re,trace_Hdyad_Hdyad]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro a _
  simp only [smul_eq_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  rw [←SchmidtTwo.conj_ses hh (c b) (c a),Complex.mul_conj,Complex.ofReal_re]
  ring

theorem holoGram_weighted_coeff {n:ℕ}(H:Matrix K K ℂ)(hh:H.IsHermitian)(c:HoloExponent n→K→ℂ):
    (∑a,tupleMonoWeight a*normSq (holoGramCoeff H c a))=
      (H*holoCov c*H*holoCov c).trace.re:=by
  rw [holoCov_square_trace H hh]
  calc
    _=∑p:HoloExponent n×HoloExponent n,
      holoTupleWeight p.1*holoTupleWeight p.2*normSq (ses H (c p.1) (c p.2)):=by
        apply Fintype.sum_equiv (tuplePairEquiv n)
        intro p
        unfold holoGramCoeff
        have e:=tupleMonoWeight_pair ((tuplePairEquiv n p).1) ((tuplePairEquiv n p).2)
        change tupleMonoWeight ((tuplePairEquiv n).symm (tuplePairEquiv n p))=_ at e
        rw [Equiv.symm_apply_apply] at e
        rw [e]
    _=_:=Fintype.sum_prod_type _

/-- Actual matrix covariance inequality for every homogeneous
holomorphic vector polynomial of individual degree at most two.
The fixed sample set is exact; constants depend only total degree,
not the number of coordinates or physical Hilbert-space dimension. -/
theorem finite_positive_covariance (n d:ℕ)(c:HoloExponent n→K→ℂ)
    (hc:∀a,c a≠0→holoDegree a=d)(H:Matrix K K ℂ)(hh:H.IsHermitian)
    (hp:∀x:SampleTuple n,0≤(ses H (holoEval c x) (holoEval c x)).re):
    (1/4:ℝ)^(2*d)*(H*covariance (holoEval c)*H*covariance (holoEval c)).trace.re≤
      (52:ℝ)^(4*d)*((H*covariance (holoEval c)).trace.re)^2:=by
  let C:=holoGramCoeff H c
  have hd(a:NoiseTuple n)(ha:C a≠0):tupleDegree a=2*d:=by
    let p:=tuplePairEquiv n a
    have h1:c p.1≠0:=by
      intro e
      apply ha
      simp [C,holoGramCoeff,p,e,ses]
    have h2:c p.2≠0:=by
      intro e
      apply ha
      simp [C,holoGramCoeff,p,e,ses]
    have h:tupleDegree a=holoDegree p.1+holoDegree p.2:=by
      have e:=tupleDegree_pair p.1 p.2
      change tupleDegree ((tuplePairEquiv n).symm p)=_ at e
      unfold p at e
      simpa using e
    rw [h,hc _ h1,hc _ h2]
    omega
  let f(x:SampleTuple n):ℝ:=(ses H (holoEval c x) (holoEval c x)).re
  have eq(x:SampleTuple n):(f x:ℂ)=familyEval monoTensor C x:=by
    rw [←holoGram_eval]
    apply Complex.ext
    · simp [f]
    · simp [f,SchmidtTwo.ses_diag_im hh]
  have h:=homogeneous_positive_moments n (2*d) C hd f hp eq
  have mean:(𝔼 x,f x)=(H*holoCov c).trace.re:=by
    unfold f
    rw [←expect_re,holoGram_expect]
  rw [mean,show 2*(2*d)=4*d by omega] at h
  change (1/4:ℝ)^(2*d)*(∑a,tupleMonoWeight a*normSq (holoGramCoeff H c a))≤_ at h
  rw [holoGram_weighted_coeff H hh] at h
  rw [holoCov_actual]
  exact h

#print axioms holoCov_actual
#print axioms finite_positive_covariance
end
end SchmidtCollar
