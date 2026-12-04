module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- Genuine finite Laurent polynomial algebra: convolution of complex
coefficients with integer indices, not pointwise multiplication. -/
abbrev Laurent := AddMonoidAlgebra ℂ ℤ

abbrev coef (p:Laurent)(n:ℤ):ℂ := p.coeff n
abbrev supp (p:Laurent):Finset ℤ := p.coeff.support

def mono (n:ℤ)(c:ℂ):Laurent := AddMonoidAlgebra.single n c
def scalar (c:ℂ):Laurent := mono 0 c

@[ext] theorem laurent_ext {p q:Laurent}(h:∀ n:ℤ,coef p n=coef q n):p=q :=
  AddMonoidAlgebra.coeff_injective (Finsupp.ext h)

@[simp] lemma coef_zero (n:ℤ):coef 0 n=0 := rfl
@[simp] lemma coef_add (p q:Laurent)(n:ℤ):coef (p+q) n=coef p n+coef q n := rfl
@[simp] lemma coef_sub (p q:Laurent)(n:ℤ):coef (p-q) n=coef p n-coef q n := rfl
@[simp] lemma coef_neg (p:Laurent)(n:ℤ):coef (-p) n= -coef p n := rfl
@[simp] lemma coef_mono (n m:ℤ)(c:ℂ):coef (mono n c) m=if n=m then c else 0 := by
  change (Finsupp.single n c) m=_
  exact Finsupp.single_apply
@[simp] lemma mono_zero (n:ℤ):mono n 0=0 := by ext j;simp
@[simp] lemma coef_one (n:ℤ):coef 1 n=if (0:ℤ)=n then 1 else 0 := by
  change (Finsupp.single (0:ℤ) (1:ℂ)) n=_
  exact Finsupp.single_apply
@[simp] lemma scalar_one : scalar 1=1 := by ext j;simp [scalar]
@[simp] lemma scalar_zero : scalar 0=0 := mono_zero _
@[simp] lemma scalar_add (a b:ℂ):scalar (a+b)=scalar a+scalar b := by
  ext j
  by_cases h:(0:ℤ)=j <;> simp [scalar,h]
@[simp] lemma scalar_sub (a b:ℂ):scalar (a-b)=scalar a-scalar b := by
  ext j
  by_cases h:(0:ℤ)=j <;> simp [scalar,h]
@[simp] lemma scalar_neg (a:ℂ):scalar (-a)= -scalar a := by
  ext j
  by_cases h:(0:ℤ)=j <;> simp [scalar,h]
@[simp] lemma mono_mul_mono (i j:ℤ)(a b:ℂ):
    mono i a*mono j b=mono (i+j) (a*b) := by
  simp [mono]
@[simp] lemma scalar_mul_scalar (a b:ℂ):scalar a*scalar b=scalar (a*b) := by
  simp [scalar]

lemma coef_eq_zero_of_notMem {p:Laurent}{n:ℤ}(h:n∉supp p):coef p n=0 :=
  Finsupp.notMem_support_iff.mp h

@[simp] lemma mem_supp_iff (p:Laurent)(n:ℤ):n∈supp p↔coef p n≠0 :=
  Finsupp.mem_support_iff

lemma coef_sum {ι:Type*}(S:Finset ι)(f:ι→Laurent)(n:ℤ):
    coef (∑ i ∈ S,f i) n=∑ i ∈ S,coef (f i) n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [Finset.sum_insert hi,coef_add,ih,Finset.sum_insert hi]

lemma mono_sum (p:Laurent): (∑ n ∈ supp p,mono n (coef p n))=p :=
  AddMonoidAlgebra.sum_coeff_single p

lemma mul_expand (p q:Laurent):
    p*q=∑ i ∈ supp p,∑ j ∈ supp q,mono (i+j) (coef p i*coef q j) :=
  AddMonoidAlgebra.mul_def p q

lemma coef_mul_full (p q:Laurent)(n:ℤ):
    coef (p*q) n=∑ i ∈ supp p,∑ j ∈ supp q,
      if i+j=n then coef p i*coef q j else 0 :=
  AddMonoidAlgebra.coeff_mul p q n

lemma coef_mul_left (p q:Laurent)(n:ℤ):
    coef (p*q) n=∑ i ∈ supp p,coef p i*coef q (n-i) := by
  rw [show coef (p*q) n=p.coeff.sum fun i c=>c*q.coeff (-i+n) from
    AddMonoidAlgebra.coeff_mul_apply_left p q n]
  apply Finset.sum_congr rfl
  intro i hi
  change coef p i*coef q (-i+n)=coef p i*coef q (n-i)
  rw [show -i+n=n-i by omega]

@[simp] lemma coef_mono_mul (p:Laurent)(i n:ℤ)(c:ℂ):
    coef (mono i c*p) n=c*coef p (n-i) := by
  unfold mono
  rw [show coef (AddMonoidAlgebra.single i c*p) n=c*coef p (-i+n) from
    AddMonoidAlgebra.coeff_single_mul_apply p c i n]
  rw [show -i+n=n-i by omega]
@[simp] lemma coef_mul_mono (p:Laurent)(i n:ℤ)(c:ℂ):
    coef (p*mono i c) n=coef p (n-i)*c := by
  rw [mul_comm p,coef_mono_mul,mul_comm]
@[simp] lemma coef_scalar_mul (p:Laurent)(n:ℤ)(c:ℂ):
    coef (scalar c*p) n=c*coef p n := by simp [scalar]
@[simp] lemma coef_mul_scalar (p:Laurent)(n:ℤ)(c:ℂ):
    coef (p*scalar c) n=coef p n*c := by simp [scalar]

/-- Holomorphic reflection across the unit circle, at the coefficient level. -/
def reflect (p:Laurent):Laurent :=
  AddMonoidAlgebra.ofCoeff
    ((p.coeff.equivMapDomain (Equiv.neg ℤ)).mapRange (star:ℂ→ℂ) (by simp))

@[simp] lemma coef_reflect (p:Laurent)(n:ℤ):coef (reflect p) n=star (coef p (-n)) := by
  unfold reflect
  change ((p.coeff.equivMapDomain (Equiv.neg ℤ)).mapRange (star:ℂ→ℂ) (by simp)) n=_
  rw [Finsupp.mapRange_apply,Finsupp.equivMapDomain_apply]
  rfl

@[simp] lemma reflect_zero : reflect 0=0 := by ext n;simp
@[simp] lemma reflect_reflect (p:Laurent):reflect (reflect p)=p := by ext n;simp
@[simp] lemma reflect_add (p q:Laurent):reflect (p+q)=reflect p+reflect q := by ext n;simp
@[simp] lemma reflect_neg (p:Laurent):reflect (-p)= -reflect p := by ext n;simp
@[simp] lemma reflect_sub (p q:Laurent):reflect (p-q)=reflect p-reflect q := by ext n;simp
@[simp] lemma reflect_mono (n:ℤ)(c:ℂ):reflect (mono n c)=mono (-n) (star c) := by
  ext j
  by_cases h:n= -j
  · have h':-n=j:=by omega
    simp [h,h']
  · have h':-n≠j:=by omega
    simp [h,h']
@[simp] lemma reflect_scalar (c:ℂ):reflect (scalar c)=scalar (star c) := by
  simp [scalar]
@[simp] lemma reflect_one : reflect 1=1 := by rw [←scalar_one,reflect_scalar];simp

lemma reflect_sum {ι:Type*}(S:Finset ι)(f:ι→Laurent):
    reflect (∑ i ∈ S,f i)=∑ i ∈ S,reflect (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [Finset.sum_insert hi,reflect_add,ih,Finset.sum_insert hi]

lemma reflect_monos (p:Laurent):
    reflect p=∑ i ∈ supp p,mono (-i) (star (coef p i)) := by
  calc
    reflect p=reflect (∑ i ∈ supp p,mono i (coef p i)):=congrArg reflect (mono_sum p).symm
    _ = _ := by rw [reflect_sum];simp_rw [reflect_mono]

/-- Reflection is multiplicative for the actual convolution algebra. -/
@[simp] lemma reflect_mul (p q:Laurent):reflect (p*q)=reflect p*reflect q := by
  calc
    reflect (p*q)=∑ i ∈ supp p,∑ j ∈ supp q,
        mono (-(i+j)) (star (coef p i*coef q j)) := by
      rw [mul_expand,reflect_sum]
      simp_rw [reflect_sum,reflect_mono]
    _ = (∑ i ∈ supp p,mono (-i) (star (coef p i)))*
        (∑ j ∈ supp q,mono (-j) (star (coef q j))) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [mono_mul_mono,neg_add,star_mul,mul_comm]
    _ = _ := by rw [←reflect_monos,←reflect_monos]

/-- Literal Fourier projection by an arbitrary set of integer frequencies. -/
def project (P:ℤ→Prop)(p:Laurent):Laurent :=
  AddMonoidAlgebra.ofCoeff (p.coeff.filter P)

@[simp] lemma coef_project (P:ℤ→Prop)(p:Laurent)(n:ℤ):
    coef (project P p) n=if P n then coef p n else 0 := by
  classical
  rfl

lemma project_add (P:ℤ→Prop)(p q:Laurent):
    project P (p+q)=project P p+project P q := by
  classical
  ext n
  by_cases h:P n <;> simp [h]
lemma project_sub (P:ℤ→Prop)(p q:Laurent):
    project P (p-q)=project P p-project P q := by
  classical
  ext n
  by_cases h:P n <;> simp [h]
lemma project_partition (P:ℤ→Prop)(p:Laurent):
    project P p+project (fun n=>¬P n) p=p := by
  classical
  ext n
  by_cases h:P n <;> simp [h]
lemma proj_support (P:ℤ→Prop)(p:Laurent):
    supp (project P p)=(supp p).filter P := by
  classical
  ext n
  by_cases h:P n <;> simp [h]

/-- A frequency support condition, phrased pointwise on actual coefficients. -/
def HasSupport (p:Laurent)(P:ℤ→Prop):Prop :=
  ∀ n:ℤ,n∈supp p→P n

lemma support_zero (P:ℤ→Prop):HasSupport 0 P := by
  intro n hn
  simp at hn
lemma support_one (P:ℤ→Prop)(h:P 0):HasSupport 1 P := by
  intro n hn
  have hn':n=0 := by
    by_contra h'
    have h'' : (0:ℤ)≠n:=Ne.symm h'
    exact (mem_supp_iff 1 n).mp hn (by simp [h''])
  simpa [hn'] using h

lemma support_mono (n:ℤ)(c:ℂ)(P:ℤ→Prop)(h:P n):HasSupport (mono n c) P := by
  intro m hm
  have e:n=m := by
    by_contra hn
    exact (mem_supp_iff _ _).mp hm (by simp [hn])
  simpa [e] using h

lemma support_weaken {p:Laurent}{P Q:ℤ→Prop}(hp:HasSupport p P)
    (h:∀ n,P n→Q n):HasSupport p Q := fun n hn=>h n (hp n hn)

lemma coef_zero_of_support {p:Laurent}{P:ℤ→Prop}(h:HasSupport p P)
    {n:ℤ}(hn:¬P n):coef p n=0 := by
  by_contra hc
  exact hn (h n ((mem_supp_iff _ _).mpr hc))

lemma support_add {p q:Laurent}{P:ℤ→Prop}(hp:HasSupport p P)(hq:HasSupport q P):
    HasSupport (p+q) P := by
  intro n hn
  by_contra h
  exact (mem_supp_iff _ _).mp hn (by rw [coef_add,coef_zero_of_support hp h,coef_zero_of_support hq h,add_zero])

lemma support_neg {p:Laurent}{P:ℤ→Prop}(hp:HasSupport p P):HasSupport (-p) P := by
  intro n hn
  by_contra h
  exact (mem_supp_iff _ _).mp hn (by rw [coef_neg,coef_zero_of_support hp h,neg_zero])

lemma support_sub {p q:Laurent}{P:ℤ→Prop}(hp:HasSupport p P)(hq:HasSupport q P):
    HasSupport (p-q) P := by rw [sub_eq_add_neg];exact support_add hp (support_neg hq)

lemma support_mul {p q:Laurent}{P Q R:ℤ→Prop}(hp:HasSupport p P)(hq:HasSupport q Q)
    (hm:∀ i j,P i→Q j→R (i+j)):HasSupport (p*q) R := by
  classical
  intro n hn
  by_contra hr
  apply (mem_supp_iff _ _).mp hn
  rw [coef_mul_full]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  apply ite_eq_right
  intro he
  exact hr (he ▸ hm i j (hp i hi) (hq j hj))

lemma support_reflect {p:Laurent}{P:ℤ→Prop}(hp:HasSupport p P):
    HasSupport (reflect p) (fun n=>P (-n)) := by
  intro n hn
  apply hp
  apply (mem_supp_iff _ _).mpr
  intro he
  exact (mem_supp_iff _ _).mp hn (by simp [he])

lemma support_project (P:ℤ→Prop)(p:Laurent):HasSupport (project P p) P := by
  intro n hn
  by_contra hp
  exact (mem_supp_iff _ _).mp hn (by simp [hp])

lemma project_eq_self {P:ℤ→Prop}{p:Laurent}(hp:HasSupport p P):project P p=p := by
  classical
  ext n
  by_cases hn:P n
  · simp [hn]
  · simp [hn,coef_zero_of_support hp hn]

/-- Exact translation of the Fourier index. -/
def shift (k:ℤ)(p:Laurent):Laurent := mono k 1*p

@[simp] lemma coef_shift (k n:ℤ)(p:Laurent):coef (shift k p) n=coef p (n-k) := by
  simp [shift]
@[simp] lemma shift_zero (p:Laurent):shift 0 p=p := by
  ext n;simp
lemma shift_add (i j:ℤ)(p:Laurent):shift i (shift j p)=shift (i+j) p := by
  ext n
  simp only [coef_shift]
  rw [show n-i-j=n-(i+j) by omega]
lemma shift_mul (i j:ℤ)(p q:Laurent):shift i p*shift j q=shift (i+j) (p*q) := by
  unfold shift
  rw [show mono i 1*p*(mono j 1*q)=(mono i 1*mono j 1)*(p*q) by ring,
    mono_mul_mono,one_mul]
lemma reflect_shift (k:ℤ)(p:Laurent):reflect (shift k p)=shift (-k) (reflect p) := by simp [shift]

/-- Actual sum of the absolute Fourier coefficients. -/
def Wnorm (p:Laurent):ℝ := ∑ n ∈ supp p,‖coef p n‖

lemma Wnorm_nonneg (p:Laurent):0≤Wnorm p := by
  apply Finset.sum_nonneg
  intro i hi
  exact norm_nonneg _

@[simp] lemma Wnorm_zero : Wnorm 0=0 := by simp [Wnorm]

lemma Wnorm_mono (n:ℤ)(c:ℂ):Wnorm (mono n c)=‖c‖ := by
  classical
  by_cases hc:c=0
  · simp [hc]
  · change (∑ j ∈ (Finsupp.single n c).support,‖(Finsupp.single n c) j‖)=_
    rw [Finsupp.support_single _ hc,Finset.sum_singleton,Finsupp.single_eq_same]

@[simp] lemma Wnorm_scalar (c:ℂ):Wnorm (scalar c)=‖c‖:=Wnorm_mono _ _
@[simp] lemma Wnorm_one : Wnorm 1=1 := by rw [←scalar_one,Wnorm_scalar,norm_one]

lemma Wnorm_on_superset (p:Laurent)(S:Finset ℤ)(h:supp p⊆S):
    Wnorm p=∑ n ∈ S,‖coef p n‖ := by
  unfold Wnorm
  apply Finset.sum_subset h
  intro n hn h'
  rw [coef_eq_zero_of_notMem h',norm_zero]

lemma Wnorm_add (p q:Laurent):Wnorm (p+q)≤Wnorm p+Wnorm q := by
  classical
  let S:=supp p∪supp q
  have hsum:supp (p+q)⊆S := by
    intro n hn
    by_contra h
    have hp:n∉supp p:=fun x=>h (Finset.mem_union_left _ x)
    have hq:n∉supp q:=fun x=>h (Finset.mem_union_right _ x)
    exact (mem_supp_iff _ _).mp hn (by simp [coef_eq_zero_of_notMem hp,coef_eq_zero_of_notMem hq])
  rw [Wnorm_on_superset (p+q) S hsum,Wnorm_on_superset p S Finset.subset_union_left,
    Wnorm_on_superset q S Finset.subset_union_right,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n hn
  rw [coef_add]
  exact norm_add_le _ _

lemma Wnorm_neg (p:Laurent):Wnorm (-p)=Wnorm p := by
  have hs:supp (-p)=supp p:=by ext n;simp
  unfold Wnorm
  rw [hs]
  simp

lemma Wnorm_sub (p q:Laurent):Wnorm (p-q)≤Wnorm p+Wnorm q := by
  simpa [sub_eq_add_neg,Wnorm_neg] using Wnorm_add p (-q)

lemma Wnorm_sum {ι:Type*}(S:Finset ι)(f:ι→Laurent):
    Wnorm (∑ i ∈ S,f i)≤∑ i ∈ S,Wnorm (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (Wnorm_add _ _).trans (add_le_add le_rfl ih)

lemma Wnorm_mul (p q:Laurent):Wnorm (p*q)≤Wnorm p*Wnorm q := by
  rw [mul_expand]
  calc
    _ ≤ ∑ i ∈ supp p,Wnorm (∑ j ∈ supp q,mono (i+j) (coef p i*coef q j)) := Wnorm_sum _ _
    _ ≤ ∑ i ∈ supp p,∑ j ∈ supp q,Wnorm (mono (i+j) (coef p i*coef q j)) := by
      apply Finset.sum_le_sum;intro i hi;exact Wnorm_sum _ _
    _ = _ := by
      simp_rw [Wnorm_mono,norm_mul]
      unfold Wnorm
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]

lemma Wnorm_reflect_le (p:Laurent):Wnorm (reflect p)≤Wnorm p := by
  rw [reflect_monos]
  exact (Wnorm_sum _ _).trans_eq (by simp_rw [Wnorm_mono];simp [Wnorm])

lemma Wnorm_reflect (p:Laurent):Wnorm (reflect p)=Wnorm p := by
  apply le_antisymm (Wnorm_reflect_le p)
  simpa using Wnorm_reflect_le (reflect p)

lemma Wnorm_project (P:ℤ→Prop)(p:Laurent):Wnorm (project P p)≤Wnorm p := by
  classical
  unfold Wnorm
  rw [proj_support]
  have he: (∑ n ∈ (supp p).filter P,‖coef (project P p) n‖)=
      ∑ n ∈ (supp p).filter P,‖coef p n‖ := by
    apply Finset.sum_congr rfl
    intro n hn
    simp [(Finset.mem_filter.mp hn).2]
  rw [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>norm_nonneg _)

lemma Wnorm_shift_le (k:ℤ)(p:Laurent):Wnorm (shift k p)≤Wnorm p := by
  unfold shift
  exact (Wnorm_mul _ _).trans_eq (by rw [Wnorm_mono,norm_one,one_mul])

lemma Wnorm_shift (k:ℤ)(p:Laurent):Wnorm (shift k p)=Wnorm p := by
  apply le_antisymm (Wnorm_shift_le _ _)
  have h:=Wnorm_shift_le (-k) (shift k p)
  simpa [shift_add] using h

lemma Wnorm_scalar_mul_le (c:ℂ)(p:Laurent):Wnorm (scalar c*p)≤‖c‖*Wnorm p := by
  exact (Wnorm_mul _ _).trans_eq (by rw [Wnorm_scalar])

lemma Wnorm_coeff_le (p:Laurent)(n:ℤ):‖coef p n‖≤Wnorm p := by
  classical
  by_cases h:n∈supp p
  · exact Finset.single_le_sum (f:=fun j=>‖coef p j‖) (fun _ _=>norm_nonneg _) h
  · rw [coef_eq_zero_of_notMem h,norm_zero]
    exact Wnorm_nonneg _

#print axioms reflect_mul
#print axioms support_mul
#print axioms Wnorm_mul
#print axioms Wnorm_reflect
end BaxterNLFT
end

