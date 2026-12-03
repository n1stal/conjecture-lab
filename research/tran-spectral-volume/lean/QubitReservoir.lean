module
public import QubitFrobeniusBall

@[expose] public section
open Matrix Complex Finset PPTBoundary
open scoped ComplexConjugate ComplexOrder BigOperators
namespace QubitCollar
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {I B:Type*} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
def localD (z:B→ℝ) (X:Matrix (I×B) (I×B) ℂ):Matrix (I×B) (I×B) ℂ:=
   fun i j=>((z i.2*z j.2:ℝ):ℂ)*X i j

theorem separable_localD (z:B→ℝ) {X:Matrix (I×B) (I×B) ℂ} (hX:Separable X):Separable (localD z X):=by
   obtain ⟨N,w,x,y,hw,eq⟩:=hX
   refine ⟨N,w,x,fun u j=>(z j:ℂ)*y u j,hw,?_⟩
   ext ⟨i,a⟩ ⟨j,b⟩
   rw [eq]
   simp only [localD,Matrix.sum_apply,Matrix.smul_apply,prodRay,vecMulVec,prodKet,Pi.star_apply,
     map_mul,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul,Finset.mul_sum]
   apply sum_congr rfl;intro u _
   simp only [Complex.real_smul,Complex.ofReal_mul,map_mul,Complex.conj_ofReal,Matrix.of_apply]
   ring
def resCoeff (S:Finset B) (q:ℝ) (i j:B):ℝ:=
  if i∈S then if j∈S then 0 else q⁻¹ else if j∈S then q⁻¹ else 1
theorem resCoeff_symm (S:Finset B) (q:ℝ) (i j:B):resCoeff S q i j=resCoeff S q j i:=by
   by_cases hi:i∈S <;> by_cases hj:j∈S <;> simp [resCoeff,hi,hj]
def resFiltered (S:Finset B) (q:ℝ) (E:Matrix (I×B) (I×B) ℂ):Matrix (I×B) (I×B) ℂ:=
   fun i j=>(resCoeff S q i.2 j.2:ℂ)*E i j
theorem resFrob_bound (S:Finset B) (q:ℝ) (hq:0<q) (h1:q≤1) (E:Matrix (I×B) (I×B) ℂ):
  q^2*eFrob (resFiltered S q E)≤eFrob E:=by
  unfold eFrob
  rw [Finset.mul_sum]
  apply sum_le_sum;intro i _
  rw [Finset.mul_sum]
  apply sum_le_sum;intro j _
  have unit:q^2≤1:=by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr h1)]
  unfold resFiltered
  by_cases hi:i.2∈S <;> by_cases hj:j.2∈S
  · simp [resCoeff,hi,hj]
  · simp [resCoeff,hi,hj,norm_mul,abs_of_pos hq,←mul_pow,←mul_assoc,hq.ne']
  · simp [resCoeff,hi,hj,norm_mul,abs_of_pos hq,←mul_pow,←mul_assoc,hq.ne']
  · simp only [resCoeff,hi,hj,ite_false,ofReal_one,one_mul]
    exact (mul_le_mul_of_nonneg_right unit (sq_nonneg _)).trans_eq (one_mul _)

def resRaw (S:Finset B) (q:ℝ) (E:Matrix (I×B) (I×B) ℂ):Matrix (I×B) (I×B) ℂ:=
   fun i j=>(if i=j then if i.2∈S then (q:ℂ)^2 else 1 else 0)+
    (if i.2∈S ∧ j.2∈S then 0 else E i j)
theorem raw_local (S:Finset B) (q:ℝ) (hq:q≠0) (E:Matrix (I×B) (I×B) ℂ):
   resRaw S q E=localD (fun i=>if i∈S then q else 1) (1+resFiltered S q E):=by
   ext i j
   by_cases eq:i=j
   · subst j;by_cases hi:i.2∈S <;> simp [resRaw,localD,resFiltered,resCoeff,hi,Matrix.one_apply,pow_two]
   · by_cases hi:i.2∈S <;> by_cases hj:j.2∈S <;>
       simp [resRaw,localD,resFiltered,resCoeff,hi,hj,Matrix.one_apply,eq,hq,←mul_assoc]

/-- The TT error is *omitted*: only TL/LT need pay one factor of 1/q.
No positivity of the leftover/reservoir is assumed. -/
theorem separable_reservoir {m n:ℕ} (T:Finset (Fin n)) (q:ℝ) (hq:0<q) (h1:q≤1)
   (E:Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ) (he:E.IsHermitian) (hE:eFrob E≤q^2):
   Separable (resRaw T q E):=by
   have hh:(resFiltered T q E).IsHermitian:=by
     ext i j;change conj ((resCoeff T q j.2 i.2:ℂ)*E j i)=(resCoeff T q i.2 j.2:ℂ)*E i j
     rw [map_mul,conj_ofReal,resCoeff_symm T q j.2 i.2]
     congr 1
     exact congrFun (congrFun he.eq i) j
   have hle:eFrob (resFiltered T q E)≤1:=by
     apply (le_of_mul_le_mul_left _ (sq_pos_of_pos hq))
     simpa only [mul_one] using (resFrob_bound T q hq h1 E).trans hE
   rw [raw_local _ _ hq.ne']
   apply separable_localD
   apply separable_hermitian_unit_ball (Matrix.isHermitian_one.add hh)
   simpa using hle
#print axioms separable_reservoir
end
end QubitCollar
