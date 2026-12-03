import Spectral
open Matrix Finset Filter Set
open scoped BigOperators ComplexConjugate ComplexOrder Topology
namespace SpinEntropy
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma QSpec.rt_mul {A : Sq n} (s : QSpec A) (X : Sq n) :
    rt (A*X) = rt (rd s.val * (s.Uᴴ*X*s.U)) := by
  calc
    rt (A*X) = rt ((s.U*rd s.val*s.Uᴴ)*X) :=
      congrArg (fun Z => rt (Z*X)) s.eqn
    _ = rt (s.U*(rd s.val*(s.Uᴴ*X))) := by simp only [Matrix.mul_assoc]
    _ = rt (rd s.val*(s.Uᴴ*X*s.U)) := by rw [rt_mul_comm s.U]; simp only [Matrix.mul_assoc]

def overlap {A B : Sq n} (a : QSpec A) (b : QSpec B) : Sq n := b.Uᴴ*a.U

lemma overlap_left {A B : Sq n} (a : QSpec A) (b : QSpec B) :
    (overlap a b)ᴴ * overlap a b = 1 := by
  unfold overlap
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc b.U,b.right,one_mul,a.left]

lemma overlap_right {A B : Sq n} (a : QSpec A) (b : QSpec B) :
    overlap a b * (overlap a b)ᴴ = 1 := by
  unfold overlap
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc a.U,a.right,one_mul,b.left]

lemma normSq_col (W : Sq n) (h : Wᴴ*W = 1) (i : n) :
    ∑ j,Complex.normSq (W j i) = 1 := by
  have he := congrArg (fun Z : Sq n => (Z i i).re) h
  simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,Complex.mul_re,
    Complex.normSq_apply,Matrix.one_apply] using he

lemma normSq_row (W : Sq n) (h : W*Wᴴ = 1) (j : n) :
    ∑ i,Complex.normSq (W j i) = 1 := by
  have he := congrArg (fun Z : Sq n => (Z j j).re) h
  simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,Complex.mul_re,
    Complex.normSq_apply,Matrix.one_apply] using he

/-- The pointwise variational score in the quantum relative entropy identity. -/
def obj (t : ℝ) (A B X : Sq n) : ℝ :=
  2 * rt (A*X) - rt (B*(X*Xᴴ)) - t * rt (A*(Xᴴ*X))

def slope {A B : Sq n} (t : ℝ) (a : QSpec A) (b : QSpec B) : ℝ :=
  ∑ j,∑ i,(a.val i)^2 * Complex.normSq (overlap a b j i) / (b.val j + t*a.val i)

lemma obj_expansion {A B : Sq n} (t : ℝ) (a : QSpec A) (b : QSpec B)
    (X : Sq n) :
    obj t A B X = ∑ j,∑ i,
      (2*a.val i*((conj (overlap a b j i))*(b.Uᴴ*X*a.U) j i).re
       - (b.val j+t*a.val i)*Complex.normSq ((b.Uᴴ*X*a.U) j i)) := by
  let W := overlap a b
  let Y := b.Uᴴ*X*a.U
  change obj t A B X = ∑ j,∑ i,
    (2*a.val i*(conj (W j i)*Y j i).re - (b.val j+t*a.val i)*Complex.normSq (Y j i))
  have h1 : a.Uᴴ*X*a.U = Wᴴ*Y := by
    dsimp [W,Y,overlap]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    symm
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc a.Uᴴ,b.right,mul_one]
  have h2 : a.Uᴴ*(Xᴴ*X)*a.U = Yᴴ*Y := by
    dsimp [Y]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    symm
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc b.U,b.right,one_mul]
  have h3 : b.Uᴴ*(X*Xᴴ)*b.U = Y*Yᴴ := by
    dsimp [Y]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    symm
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc a.U,a.right,one_mul]
  have hh1 : rt (A*X) = ∑ j,∑ i,a.val i*(conj (W j i)*Y j i).re := by
    rw [a.rt_mul,h1,rt_rd_mul]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,Finset.mul_sum]
    rw [Finset.sum_comm]
    rfl
  have hh2 : rt (A*(Xᴴ*X)) = ∑ j,∑ i,a.val i*Complex.normSq (Y j i) := by
    rw [a.rt_mul,h2,rt_rd_mul]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [Complex.mul_re,Complex.normSq_apply]
  have hh3 : rt (B*(X*Xᴴ)) = ∑ j,∑ i,b.val j*Complex.normSq (Y j i) := by
    rw [b.rt_mul,h3,rt_rd_mul]
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,Finset.mul_sum,Complex.mul_re,
      Complex.normSq_apply]
  rw [obj,hh1,hh2,hh3]
  simp_rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  congr 1; ext j
  congr 1; ext i
  ring

lemma quadratic_bound (a c : ℝ) (hc : 0<c) (w y : ℂ) :
    2*a*(conj w*y).re-c*Complex.normSq y ≤ a^2*Complex.normSq w/c := by
  apply (le_div_iff₀ hc).2
  simp [Complex.normSq_apply,Complex.mul_re]
  nlinarith [sq_nonneg (c*y.re-a*w.re),sq_nonneg (c*y.im-a*w.im)]

lemma quadratic_exact (a c : ℝ) (hc : 0<c) (w : ℂ) :
    2*a*(conj w*((a/c : ℝ):ℂ)*w).re-c*Complex.normSq (((a/c : ℝ):ℂ)*w)
    = a^2*Complex.normSq w/c := by
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  field_simp
  ring

lemma obj_le_slope {A B : Sq n} (t : ℝ) (ht : 0≤t) (a : QSpec A) (b : QSpec B)
    (ha : ∀ i,0<a.val i) (hb : ∀ j,0<b.val j) (X : Sq n) :
    obj t A B X ≤ slope t a b := by
  rw [obj_expansion,slope]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i _
  exact quadratic_bound _ _ (add_pos_of_pos_of_nonneg (hb j) (mul_nonneg ht (ha i).le)) _ _

lemma slope_attain {A B : Sq n} (t : ℝ) (ht : 0≤t) (a : QSpec A) (b : QSpec B)
    (ha : ∀ i,0<a.val i) (hb : ∀ j,0<b.val j) :
    ∃ X : Sq n, obj t A B X = slope t a b := by
  let Y : Sq n := fun j i => ((a.val i/(b.val j+t*a.val i) : ℝ):ℂ)*overlap a b j i
  let X := b.U*Y*a.Uᴴ
  have h : b.Uᴴ*X*a.U = Y := by
    dsimp [X]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,b.left,one_mul,
      Matrix.mul_assoc,a.left,mul_one]
  refine ⟨X,?_⟩
  rw [obj_expansion,h,slope]
  congr 1; ext j
  congr 1; ext i
  dsimp [Y]
  rw [← mul_assoc (conj _)]
  exact quadratic_exact _ _ (add_pos_of_pos_of_nonneg (hb j) (mul_nonneg ht (ha i).le)) _

lemma rt_sum {k : Type*} [Fintype k] (A : k→Sq n) :
    rt (∑ i,A i) = ∑ i,rt (A i) := by
  simp [rt,Matrix.trace_sum,Complex.re_sum]

lemma obj_sum {k : Type*} [Fintype k] (p : k→ℝ) (A B : k→Sq n) (t : ℝ) (X : Sq n) :
    obj t (∑ i,p i • A i) (∑ i,p i • B i) X = ∑i,p i * obj t (A i) (B i) X := by
  simp only [obj,Matrix.sum_mul,Matrix.smul_mul,rt_sum,rt_smul,Finset.mul_sum,← Finset.sum_sub_distrib]
  congr 1; ext i; ring

theorem slope_convex {k : Type*} [Fintype k] (p : k→ℝ) (hp : ∀ i,0≤p i)
    (A B : k→Sq n) (a : ∀ i,QSpec (A i)) (b : ∀ i,QSpec (B i))
    (ha : ∀ i j,0<(a i).val j) (hb : ∀ i j,0<(b i).val j)
    (aa : QSpec (∑ i,p i•A i)) (bb : QSpec (∑ i,p i•B i))
    (haa : ∀ j,0<aa.val j) (hbb : ∀ j,0<bb.val j)
    (t : ℝ) (ht : 0≤t) :
    slope t aa bb ≤ ∑ i,p i*slope t (a i) (b i) := by
  obtain ⟨X,hX⟩ := slope_attain t ht aa bb haa hbb
  rw [← hX,obj_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (obj_le_slope t ht (a i) (b i) (ha i) (hb i) X) (hp i)

#print axioms slope_convex
end
end SpinEntropy
