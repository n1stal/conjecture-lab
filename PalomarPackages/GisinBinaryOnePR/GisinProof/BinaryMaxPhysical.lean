module
public import GisinProof.BinaryDiagonalKet
public import GisinProof.BinaryFrameCore
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
noncomputable section

open scoped BigOperators Matrix
namespace BinaryOnePR
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

abbrev DirD (d:ℕ) := {v : Fin d→Fin 11 // ∃ i,v i≠5}

def dotD {d:ℕ}(u v:DirD d) : ℤ :=
  ∑ i,coord (u.val i)*coord (v.val i)

def rval {d:ℕ}(v:DirD d)(i:Fin d) : ℝ := coord (v.val i)

def dotR {d:ℕ}(u v:DirD d) : ℝ :=
  ∑ i,rval u i*rval v i

theorem coord_zero_iff (n:Fin 11) : coord n=0 ↔ n=5 := by
  constructor
  · intro h
    apply Fin.ext
    unfold coord at h
    omega
  · intro h
    subst n
    decide

theorem dotD_symm {d:ℕ}(u v:DirD d) : dotD u v=dotD v u := by
  unfold dotD
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem dotD_pos {d:ℕ}(v:DirD d) : 0<dotD v v := by
  obtain ⟨i,hi⟩ := v.property
  have hne : coord (v.val i)≠0 := fun he => hi ((coord_zero_iff _).mp he)
  have hp : 0<coord (v.val i)*coord (v.val i) := by
    exact mul_self_pos.mpr hne
  have hle : coord (v.val i)*coord (v.val i)≤dotD v v := by
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (coord (v.val j)))
      (Finset.mem_univ i)
  exact hp.trans_le hle

theorem dot_cast {d:ℕ}(u v:DirD d) : (dotD u v:ℝ)=dotR u v := by
  unfold dotD dotR rval
  push_cast <;> rfl

theorem dotR_pos {d:ℕ}(v:DirD d) : 0<dotR v v := by
  rw [←dot_cast]
  exact_mod_cast dotD_pos v

theorem orth_ne {d:ℕ}{u v:DirD d}(h:dotD u v=0) : u≠v := by
  intro he
  subst v
  exact (ne_of_gt (dotD_pos u)) h

/-- Actual real rank-one orthogonal projector onto a nonzero rational
direction.  The other outcome is its orthogonal complement. -/
def yesReal {d:ℕ}(v:DirD d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => rval v i*rval v j / dotR v v

def rayReal {d:ℕ}(v:DirD d)(out:Bool) : Matrix (Fin d) (Fin d) ℝ :=
  if out then yesReal v else fun i j => (if i=j then 1 else 0)-yesReal v i j

def rayP {d:ℕ}(v:DirD d)(out:Bool) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => (rayReal v out i j:ℂ)

theorem yesReal_idempotent {d:ℕ}(v:DirD d) : yesReal v*yesReal v=yesReal v := by
  ext i j
  rw [Matrix.mul_apply]
  calc
    _ = ∑ k:Fin d,(rval v i*rval v j/(dotR v v)^2)*(rval v k*rval v k) := by
      apply Finset.sum_congr rfl
      intro k hk
      unfold yesReal
      ring
    _ = (rval v i*rval v j/(dotR v v)^2)*dotR v v := by
      change (∑ k:Fin d,(rval v i*rval v j/(dotR v v)^2)*(rval v k*rval v k)) =
        (rval v i*rval v j/(dotR v v)^2)*(∑ k:Fin d,rval v k*rval v k)
      rw [Finset.mul_sum]
    _ = yesReal v i j := by
      unfold yesReal
      field_simp [ne_of_gt (dotR_pos v)] <;> ring

theorem rayP_yes_idempotent {d:ℕ}(v:DirD d) :
    rayP v true*rayP v true=rayP v true := by
  ext i j
  have hh := congrArg (fun A:Matrix (Fin d) (Fin d) ℝ => (A i j:ℂ))
    (yesReal_idempotent v)
  simpa [rayP,rayReal,Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul] using hh

theorem rayP_false {d:ℕ}(v:DirD d) : rayP v false=1-rayP v true := by
  ext i j
  by_cases h:i=j <;>
    simp [rayP,rayReal,Matrix.one_apply,h,Complex.ofReal_sub]

theorem rayP_yes_hermitian {d:ℕ}(v:DirD d) :
    (rayP v true)ᴴ=rayP v true := by
  ext i j
  simp [rayP,rayReal,yesReal,Matrix.conjTranspose_apply,Complex.star_def,mul_comm]

theorem rayP_hermitian {d:ℕ}(v:DirD d)(a:Bool) : (rayP v a)ᴴ=rayP v a := by
  cases a
  · rw [rayP_false,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,rayP_yes_hermitian]
  · exact rayP_yes_hermitian v

theorem rayP_idempotent {d:ℕ}(v:DirD d)(a:Bool) : rayP v a*rayP v a=rayP v a := by
  cases a
  · rw [rayP_false,sub_mul,one_mul,mul_sub,mul_one,rayP_yes_idempotent,sub_self,sub_zero]
  · exact rayP_yes_idempotent v

theorem rayP_complete {d:ℕ}(v:DirD d) : rayP v true+rayP v false=1 := by
  rw [rayP_false]
  abel

/-- The raw binary Born table of the normalized maximally entangled state
on the actual complex d by d Hilbert spaces. -/
def maxTarget (d:ℕ) (u v:DirD d) (a b:Bool) : ℝ :=
  diagBorn (fun _ : Fin d => 1) (rayP u a) (rayP v b)

theorem maxBorn_real {d:ℕ}(u v:DirD d)(a b:Bool) :
    maxTarget d u v a b =
      (∑ i:Fin d,∑ j:Fin d,rayReal u a i j*rayReal v b i j)/(d:ℝ) := by
  rw [maxTarget,diagBorn_contract]
  simp only [Complex.ofReal_one,one_mul,mul_one,one_pow,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul, mul_one]
  unfold rayP
  simp_rw [←Complex.ofReal_mul,←Complex.ofReal_sum,Complex.ofReal_re] <;> simp

theorem yes_inner {d:ℕ}(u v:DirD d) :
    (∑ i:Fin d,∑ j:Fin d,yesReal u i j*yesReal v i j) =
      (dotR u v)^2/(dotR u u*dotR v v) := by
  let C := (dotR u u*dotR v v)⁻¹
  calc
    _ = ∑ i:Fin d,∑ j:Fin d,
        (rval u i*rval v i)*(rval u j*rval v j)*C := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      unfold yesReal C
      field_simp [ne_of_gt (dotR_pos u),ne_of_gt (dotR_pos v)] <;> ring
    _ = (∑ i:Fin d,∑ j:Fin d,
        (rval u i*rval v i)*(rval u j*rval v j))*C := by
      simp_rw [Finset.sum_mul]
    _ = (dotR u v*dotR u v)*C := by
      congr 1
      unfold dotR
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
    _ = _ := by unfold C; rw [pow_two,div_eq_mul_inv]

theorem yes_self_inner {d:ℕ}(v:DirD d) :
    (∑ i:Fin d,∑ j:Fin d,yesReal v i j*yesReal v i j)=1 := by
  rw [yes_inner,pow_two,div_self]
  exact mul_ne_zero (ne_of_gt (dotR_pos v)) (ne_of_gt (dotR_pos v))

theorem yes_delta_inner {d:ℕ}(v:DirD d) :
    (∑ i:Fin d,∑ j:Fin d,yesReal v i j*(if i=j then 1 else 0))=1 := by
  calc
    _ = ∑ i:Fin d,yesReal v i i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hne
        simp [Ne.symm hne]
      · simp
    _ = (∑ i:Fin d,rval v i*rval v i)*(dotR v v)⁻¹ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rfl
    _ = dotR v v*(dotR v v)⁻¹ := rfl
    _ = 1 := mul_inv_cancel₀ (ne_of_gt (dotR_pos v))

theorem max_diag_tt {d:ℕ}(v:DirD d) :
    maxTarget d v v true true=1/(d:ℝ) := by
  rw [maxBorn_real]
  change (∑ i:Fin d,∑ j:Fin d,yesReal v i j*yesReal v i j)/(d:ℝ)=_
  rw [yes_self_inner]

theorem max_diag_tf {d:ℕ}(v:DirD d) : maxTarget d v v true false=0 := by
  rw [maxBorn_real]
  change (∑ i:Fin d,∑ j:Fin d,yesReal v i j*
      ((if i=j then 1 else 0)-yesReal v i j))/(d:ℝ)=0
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  rw [yes_delta_inner,yes_self_inner,sub_self,zero_div]

theorem max_symm {d:ℕ}(u v:DirD d)(a b:Bool) :
    maxTarget d u v a b=maxTarget d v u b a := by
  rw [maxBorn_real,maxBorn_real]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem max_diag_ft {d:ℕ}(v:DirD d) : maxTarget d v v false true=0 := by
  rw [max_symm,max_diag_tf]

theorem max_orthogonal_zero {d:ℕ}(u v:DirD d)(h:dotD u v=0) :
    maxTarget d u v true true=0 := by
  rw [maxBorn_real]
  change (∑ i:Fin d,∑ j:Fin d,yesReal u i j*yesReal v i j)/(d:ℝ)=0
  rw [yes_inner]
  have hd : dotR u v=0 := by rw [←dot_cast,h]; norm_num
  rw [hd]
  simp

#print axioms maxBorn_real
#print axioms rayP_idempotent
#print axioms max_orthogonal_zero
end BinaryOnePR
