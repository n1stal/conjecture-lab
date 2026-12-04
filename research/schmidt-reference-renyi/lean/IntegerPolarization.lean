module
public import WalshFinite
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin

/-! Polarization of homogeneous nonnegative products of linear forms over F₂. -/
@[expose] public section
noncomputable section
namespace E27
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

/-- Sum of products with sign characters. Fourier expansion leaves only
nonnegative coefficients, so replacing each signed difference by its
absolute value cannot decrease the sum. -/
theorem sign_product_abs {ι ρ:Type*}[Fintype ι][DecidableEq ι][Fintype ρ][DecidableEq ρ]
    (u w:ι→ℝ)(β:ι→(ρ→Bit)→Bit)(hu:∀j,0≤u j)
    (hβ:∀ j x y,β j (x+y)=β j x+β j y):
    (∑ x : ρ → Bit, (∏ j : ι, (u j + bitChar (β j x) * w j))) ≤
      (∑ x : ρ → Bit, (∏ j : ι, (u j + bitChar (β j x) * |w j|))) := by
  classical
  have form (v:ι→ℝ):
      (∑ x : ρ → Bit, (∏ j : ι, (u j + bitChar (β j x) * v j))) =
      ∑ S:Finset ι,((∏ j∈S,u j)*(∏ j∈Sᶜ,v j))*
        (∑ x:ρ→Bit,bitChar (∑ j∈Sᶜ,β j x)):=by
    simp_rw [Fintype.prod_add]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.prod_mul_distrib,bitChar_sum]
    ring
  rw [form,form]
  apply Finset.sum_le_sum
  intro S _
  apply mul_le_mul_of_nonneg_right
  · apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun j hj=>hu j))
    rw [← Finset.abs_prod]
    exact le_abs_self _
  · apply signed_sum_nonneg
    intro x y
    simp only [hβ,Finset.sum_add_distrib]

/-- The axis half-space of actual bit vectors with bit i zero. -/
abbrev Axis (n:ℕ)(i:Fin n) := {x:H n // x i=0}

def scaleBit {n}(b:Bit)(v:H n):H n:=fun i=>b*v i
@[simp] lemma scaleBit_zero {n}(v:H n):scaleBit 0 v=0:=by funext i; simp [scaleBit]
@[simp] lemma scaleBit_one {n}(v:H n):scaleBit 1 v=v:=by funext i; simp [scaleBit]
lemma scaleBit_add {n}(a b:Bit)(v:H n):scaleBit (a+b) v=scaleBit a v+scaleBit b v:=by
  funext i
  simp [scaleBit,add_mul]
lemma scaleBit_sum {n}{ρ:Type*}(s:Finset ρ)(b:ρ→Bit)(v:H n):
    scaleBit (∑ j∈s,b j) v=∑ j∈s,scaleBit (b j) v:=by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [hj,scaleBit_add,ih]

def axisLow {n}(v:H n)(i:Fin n)(x:H n):H n:=x+scaleBit (x i) v
lemma axisLow_mem {n}(v:H n)(i:Fin n)(hi:v i=1)(x:H n):axisLow v i x i=0:=by
  change x i+x i*v i=0
  rw [hi,mul_one,bit_self]
lemma axisLow_recombine {n}(v:H n)(i:Fin n)(x:H n):
    axisLow v i x+scaleBit (x i) v=x:=h_add_flip _ _

/-- Splitting by a chosen nonzero pivot yields an exact finite bijection. -/
def splitAxis {n}(v:H n)(i:Fin n)(hi:v i=1):H n≃Axis n i×Bit where
  toFun x:=(⟨axisLow v i x,axisLow_mem v i hi x⟩,x i)
  invFun p:=p.1.val+scaleBit p.2 v
  left_inv x:=axisLow_recombine v i x
  right_inv p:=by
    have hb:(p.1.val+scaleBit p.2 v) i=p.2:=by
      change p.1.val i+p.2*v i=p.2
      rw [p.1.property,hi,mul_one,zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change axisLow v i (p.1.val+scaleBit p.2 v)=p.1.val
      unfold axisLow
      rw [hb,h_add_flip]
    · exact hb

def splitAssignments {n}{ρ:Type*}(v:H n)(i:Fin n)(hi:v i=1):
    (ρ→H n)≃(ρ→Axis n i)×(ρ→Bit) where
  toFun x:=(fun j=>(splitAxis v i hi (x j)).1,fun j=>(splitAxis v i hi (x j)).2)
  invFun p:=fun j=>(splitAxis v i hi).symm (p.1 j,p.2 j)
  left_inv x:=by funext j; exact (splitAxis v i hi).left_inv (x j)
  right_inv p:=by
    apply Prod.ext
    · funext j
      exact congrArg Prod.fst ((splitAxis v i hi).right_inv (p.1 j,p.2 j))
    · funext j
      exact congrArg Prod.snd ((splitAxis v i hi).right_inv (p.1 j,p.2 j))

/-- On each true affine line parallel to v, put the larger amplitude
at its bit-i zero endpoint. -/
def polarize {n}(v:H n)(i:Fin n)(f:H n→ℝ)(x:H n):ℝ:=
  if x i=0 then max (f x) (f (x+v)) else min (f x) (f (x+v))

lemma polarization_pair {n}(v:H n)(i:Fin n)(hi:v i=1)(f:H n→ℝ)
    (y:H n)(hy:y i=0)(b:Bit):
    f (y+scaleBit b v)=(f y+f (y+v))/2+bitChar b*((f y-f (y+v))/2) ∧
    polarize v i f (y+scaleBit b v)=(f y+f (y+v))/2+
      bitChar b*|(f y-f (y+v))/2|:=by
  rcases bit_cases b with rfl|rfl
  · simp only [scaleBit_zero,add_zero,bitChar_zero,one_mul]
    constructor
    · ring
    · unfold polarize; rw [ite_eq_left hy]
      rcases le_total (f y) (f (y+v)) with h|h
      · rw [max_eq_right h,abs_of_nonpos (by linarith : (f y-f (y+v))/2≤0)]
        ring
      · rw [max_eq_left h,abs_of_nonneg (by linarith : 0≤(f y-f (y+v))/2)]
        ring
  · simp only [scaleBit_one,bitChar_one,neg_one_mul]
    constructor
    · ring
    · have hb:(y+v) i≠0:=by simp [Pi.add_apply,hy,hi]
      unfold polarize; rw [ite_eq_right hb,h_add_flip]
      rcases le_total (f y) (f (y+v)) with h|h
      · rw [min_eq_right h,abs_of_nonpos (by linarith : (f y-f (y+v))/2≤0)]
        ring
      · rw [min_eq_left h,abs_of_nonneg (by linarith : 0≤(f y-f (y+v))/2)]
        ring

/-- Each linear form is a sum of distinct coordinates; this is the
actual Boolean linear-form problem, not an assumed nonnegative kernel. -/
def linearProduct {n}{ρ ι:Type*}[Fintype ρ][DecidableEq ρ][Fintype ι][DecidableEq ι]
    (L:ι→Finset ρ)(f:H n→ℝ):ℝ:=∑ x:ρ→H n,∏ j:ι,f (∑ l∈L j,x l)

/-- Exact arbitrary linear-form rearrangement. -/
theorem linearProduct_polarize {n}{ρ ι:Type*}[Fintype ρ][DecidableEq ρ][Fintype ι][DecidableEq ι]
    (L:ι→Finset ρ)(f:H n→ℝ)(hf:∀x,0≤f x)(v:H n)(i:Fin n)(hi:v i=1):
    linearProduct L f≤linearProduct L (polarize v i f):=by
  classical
  let E:=splitAssignments (ρ:=ρ) v i hi
  have form (g:H n→ℝ):linearProduct L g=
      ∑ y:ρ→Axis n i,∑ b:ρ→Bit,
        ∏ j:ι,g ((∑ l∈L j,(y l).val)+scaleBit (∑ l∈L j,b l) v):=by
    unfold linearProduct
    rw [← Equiv.sum_comp E.symm,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.prod_congr rfl
    intro j _
    congr 1
    change (∑ l∈L j, ((y l).val+scaleBit (b l) v)) = _
    rw [Finset.sum_add_distrib,scaleBit_sum]
  rw [form,form]
  apply Finset.sum_le_sum
  intro y _
  let Y:ι→H n:=fun j=>∑ l∈L j,(y l).val
  let β:ι→(ρ→Bit)→Bit:=fun j b=>∑ l∈L j,b l
  have hy:∀j,Y j i=0:=by
    intro j
    simp [Y,Finset.sum_apply,fun l=>(y l).property]
  let u:ι→ℝ:=fun j=>(f (Y j)+f (Y j+v))/2
  let w:ι→ℝ:=fun j=>(f (Y j)-f (Y j+v))/2
  have hu:∀j,0≤u j:=fun j=>div_nonneg (add_nonneg (hf (Y j)) (hf (Y j+v))) (by norm_num)
  have hβ:∀ j b c,β j (b+c)=β j b+β j c:=by
    intros; simp [β,Pi.add_apply,Finset.sum_add_distrib]
  have he:∀ b j,f (Y j+scaleBit (β j b) v)=u j+bitChar (β j b)*w j:=
    fun b j=>(polarization_pair v i hi f (Y j) (hy j) (β j b)).1
  have he':∀ b j,polarize v i f (Y j+scaleBit (β j b) v)=
      u j+bitChar (β j b)*|w j|:=
    fun b j=>(polarization_pair v i hi f (Y j) (hy j) (β j b)).2
  change (∑b,∏j,f (Y j+scaleBit (β j b) v))≤
    ∑b,∏j,polarize v i f (Y j+scaleBit (β j b) v)
  simp_rw [he,he']
  exact sign_product_abs u w β hu hβ

#print axioms sign_product_abs
#print axioms linearProduct_polarize
end E27
end
