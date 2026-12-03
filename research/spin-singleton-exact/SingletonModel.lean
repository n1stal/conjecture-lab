import AdaptiveTree
import GramEntropy
open Matrix Finset Filter Set
open scoped BigOperators ComplexConjugate ComplexOrder Topology
namespace SpinEntropy
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {n : ℕ}
abbrev RestIndex (i : Fin n) := {j : Fin n // j≠i}
abbrev RestBits (i : Fin n) := RestIndex i→Bool
abbrev Label (n : ℕ) := Fin n×Bool

def cutBits (i : Fin n) (x : Bits n) : RestBits i := fun j => x j.val

def joinBits (i : Fin n) (b : Bool) (x : RestBits i) : Bits n :=
  fun j => if h:j=i then b else x ⟨j,h⟩

@[simp] lemma joinBits_self (i : Fin n) (b : Bool) (x : RestBits i) : joinBits i b x i=b := by simp [joinBits]
@[simp] lemma joinBits_other (i : Fin n) (b : Bool) (x : RestBits i) (j : RestIndex i) :
    joinBits i b x j.val=x j := by simp [joinBits,j.property]
@[simp] lemma cut_joinBits (i : Fin n) (b : Bool) (x : RestBits i) :
    cutBits i (joinBits i b x)=x := by ext j; simp [cutBits]

def splitBits (i : Fin n) : Bits n ≃ Bool×RestBits i where
  toFun x := (x i,cutBits i x)
  invFun y := joinBits i y.1 y.2
  left_inv x := by
    ext j
    by_cases h:j=i <;> simp [joinBits,cutBits,h]
  right_inv y := by simp

theorem sum_splitBits {R : Type*} [AddCommMonoid R] (i : Fin n) (F : Bits n→R) :
    ∑ x,F x = ∑ b : Bool,∑ y : RestBits i,F (joinBits i b y) := by
  calc
    ∑ x,F x = ∑ q : Bool×RestBits i,F (joinBits i q.1 q.2) :=
      (Fintype.sum_equiv (splitBits i).symm _ F (fun _ => rfl)).symm
    _ = _ := by rw [Fintype.sum_prod_type]

variable {s : Type*} [Fintype s] [DecidableEq s]

/-- Every retained pure vector is genuinely an arbitrary complex tensor state on every
site other than the one white erased qubit, and any common spectator. -/
abbrev Prog (n : ℕ) (s : Type*) := (i : Fin n) → RestBits i×s→ℂ

def amplitude (p : Fin n→ℝ) (f : Prog n s) :
    Matrix (Bits n×s) (Label n) ℂ :=
  fun x k => if x.1 k.1=k.2 then ((Real.sqrt (p k.1/2)):ℂ)*f k.1 (cutBits k.1 x.1,x.2) else 0

/-- The actual physical single-white-erasure density matrix, in the tensor product basis. -/
def singletonPureDensity (p : Fin n→ℝ) (f : Prog n s) : Sq (Bits n×s) :=
  fun x y => ∑ i, if x.1 i=y.1 i then ((p i/2 : ℝ):ℂ)*
    f i (cutBits i x.1,x.2)*conj (f i (cutBits i y.1,y.2)) else 0

lemma amplitude_physical (p : Fin n→ℝ) (f : Prog n s) (hp : ∀ i,0≤p i) :
    amplitude p f*(amplitude p f)ᴴ=singletonPureDensity p f := by
  ext ⟨x,a⟩ ⟨y,b⟩
  simp only [singletonPureDensity,Matrix.mul_apply,Fintype.sum_prod_type,amplitude,
    Matrix.conjTranspose_apply]
  congr 1;ext i
  have h : ((Real.sqrt (p i/2):ℝ):ℂ)*((Real.sqrt (p i/2):ℝ):ℂ)=((p i/2:ℝ):ℂ) := by
    rw [← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (div_nonneg (hp i) (by norm_num))]
  have hs : star (((Real.sqrt (p i/2):ℝ):ℂ))=((Real.sqrt (p i/2):ℝ):ℂ) :=
    Complex.conj_ofReal _
  cases hx:x i <;> cases hy:y i <;>
    simp only [Fintype.sum_bool,hx,hy,Bool.true_eq_false,Bool.false_eq_true,ite_true,ite_false,
      mul_zero,zero_mul,star_zero,add_zero,zero_add,star_mul,hs,Complex.conj_ofReal] <;>
    rw [← h] <;> simp only [starRingEnd_apply] <;> ring

lemma amplitude_colmass (p : Fin n→ℝ) (f : Prog n s) (hp : ∀ i,0≤p i)
    (hf : ∀ i,massV (f i)=1) (i : Fin n) (b : Bool) :
    ∑ x : Bits n×s,Complex.normSq (amplitude p f x (i,b))=p i/2 := by
  have hnorm : Complex.normSq ((Real.sqrt (p i/2):ℝ):ℂ)=p i/2 := by
    have hnon : 0≤p i/2 := div_nonneg (hp i) (by norm_num)
    simp only [Complex.normSq_apply,Complex.ofReal_re,Complex.ofReal_im,mul_zero,add_zero,← pow_two]
    rw [show (0:ℝ)^2=0 by norm_num,add_zero]
    exact Real.sq_sqrt hnon
  have hmass : (∑ x : RestBits i,∑ a : s,Complex.normSq (f i (x,a)))=1 := by
    simpa only [massV,Fintype.sum_prod_type] using hf i
  rw [Fintype.sum_prod_type,sum_splitBits i]
  simp only [amplitude,joinBits_self,cut_joinBits]
  cases b <;>
    simp only [Fintype.sum_bool,Bool.true_eq_false,Bool.false_eq_true,ite_true,ite_false,
      Complex.normSq_zero,Complex.normSq_mul,Finset.sum_const_zero,add_zero,zero_add,hnorm] <;>
    simp_rw [← Finset.mul_sum,hmass,mul_one]

lemma amplitude_gram_block (p : Fin n→ℝ) (f : Prog n s) (hp : ∀ i,0≤p i)
    (hf : ∀ i,massV (f i)=1) (i : Fin n) (b c : Bool) :
    ((amplitude p f)ᴴ*(amplitude p f)) (i,b) (i,c)=if b=c then ((p i/2 : ℝ):ℂ) else 0 := by
  by_cases h:b=c
  · subst c
    simp only [ite_true,Matrix.mul_apply,Matrix.conjTranspose_apply]
    have hterm (x : Bits n×s) :
      star (amplitude p f x (i,b))*amplitude p f x (i,b)=(Complex.normSq (amplitude p f x (i,b)):ℂ) := by
      rw [mul_comm]; exact Complex.mul_conj _
    simp_rw [hterm,← Complex.ofReal_sum,amplitude_colmass p f hp hf i b]
  · simp only [h,ite_false,Matrix.mul_apply,Matrix.conjTranspose_apply]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hxb:x.1 i=b
    · have hxc:x.1 i≠c := by rwa [hxb]
      simp [amplitude,hxb,hxc,h]
    · simp [amplitude,hxb]

def rawAmp (p : Fin n→ℝ) (f : Prog n s) : Bits n→(s×Label n)→ℂ :=
  fun x j => amplitude p f (x,j.1) j.2

lemma amplitude_mass (p : Fin n→ℝ) (f : Prog n s) (hp : ∀ i,0≤p i) (hp1 : ∑ i,p i=1)
    (hf : ∀ i,massV (f i)=1) : totalMass (rawAmp p f)=1 := by
  unfold totalMass massV rawAmp
  have hcol (k : Label n) : (∑ x : Bits n,∑ a : s,Complex.normSq (amplitude p f (x,a) k))=p k.1/2 := by
    simpa only [Fintype.sum_prod_type] using amplitude_colmass p f hp hf k.1 k.2
  have hh : (∑ k : Label n,∑ x : Bits n,∑ a : s,Complex.normSq (amplitude p f (x,a) k))=1 := by
    simp_rw [hcol]
    rw [Fintype.sum_prod_type]
    have he (i : Fin n) : (∑ _ : Bool,p i/2)=p i := by simp [Fintype.sum_bool]; ring
    simp_rw [he,hp1]
  calc
    _ = ∑ x : Bits n,∑ a : s,∑ k : Label n,Complex.normSq (amplitude p f (x,a) k) := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ x : Bits n,∑ k : Label n,∑ a : s,Complex.normSq (amplitude p f (x,a) k) := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ = ∑ k : Label n,∑ x : Bits n,∑ a : s,Complex.normSq (amplitude p f (x,a) k) := Finset.sum_comm
    _ = 1 := hh

lemma coeff_split (t : QTree n) (z : Bits n) (i : Fin n) (b : Bool) (x : RestBits i) :
    t.coeff z (joinBits i b x) = t.local z i (z i) b *
      ∏ j : RestIndex i,t.local z j.val (z j.val) (x j) := by
  rw [t.coeff_product,← Finset.mul_prod_erase Finset.univ
      (fun j => t.local z j (z j) (joinBits i b x j)) (Finset.mem_univ i)]
  simp only [joinBits_self]
  congr 1
  rw [Finset.prod_subtype (p:=fun j:Fin n => j≠i) _ (fun j => by simp)]
  apply Finset.prod_congr rfl
  intro j _
  simp only [joinBits_other]

def transformedAmp (t : QTree n) (p : Fin n→ℝ) (f : Prog n s) (z : Bits n) :
    Matrix s (Label n) ℂ := fun a k => transform t (rawAmp p f) z (a,k)

lemma transformed_factor (t : QTree n) (p : Fin n→ℝ) (f : Prog n s)
    (z : Bits n) (i : Fin n) (a : s) :
    ∃ c : ℂ, ∀ b : Bool, transformedAmp t p f z a (i,b)=t.local z i (z i) b*c := by
  refine ⟨∑ x : RestBits i, (∏ j : RestIndex i,t.local z j.val (z j.val) (x j))*
    ((Real.sqrt (p i/2):ℝ):ℂ)*f i (x,a),?_⟩
  intro b
  simp only [transformedAmp,transform,rawAmp]
  rw [sum_splitBits i]
  simp only [amplitude,joinBits_self,cut_joinBits,coeff_split]
  cases b <;> simp [Fintype.sum_bool,Finset.mul_sum,mul_assoc]

#print axioms amplitude_physical
#print axioms transformed_factor
end
end SpinEntropy
