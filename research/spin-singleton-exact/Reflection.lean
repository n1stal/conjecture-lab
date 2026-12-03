import AdaptiveTree
import Spectral
open Matrix Finset Filter Set
open scoped BigOperators ComplexConjugate ComplexOrder Topology
namespace SpinEntropy
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def qSign (b : Bool) : Q2 := rd (fun a => if a=b then 1 else -1)

lemma qSign_h (b : Bool) : (qSign b)ᴴ=qSign b := by
  ext i j
  cases i <;> cases j <;> cases b <;>
    simp [qSign,rd,Matrix.diagonal,Matrix.conjTranspose_apply]

lemma qSign_sq (b : Bool) : qSign b*qSign b=1 := by
  ext i j
  cases i <;> cases j <;> cases b <;> simp [qSign,rd,Matrix.diagonal,Matrix.mul_apply,
    Fintype.sum_bool,Matrix.one_apply]

lemma qSign_neg (b : Bool) : qSign (!b) = -qSign b := by
  ext i j
  cases b <;> cases i <;> cases j <;> simp [qSign,rd,Matrix.diagonal]

/-- Reflection fixing the conjugated measured row and negating the other row. -/
def reflect (U : Q2) (b : Bool) : Q2 := Uᴴ*qSign b*U

lemma reflect_h (U : Q2) (b : Bool) : (reflect U b)ᴴ=reflect U b := by
  simp only [reflect,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,qSign_h,Matrix.mul_assoc]

lemma reflect_sq (U : Q2) (h : qubitUnitary U) (b : Bool) : reflect U b*reflect U b=1 := by
  unfold reflect
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᴴ,h.2,one_mul,← Matrix.mul_assoc (qSign b),qSign_sq,one_mul,h.1]

lemma reflect_neg (U : Q2) (b : Bool) : reflect U (!b)= -reflect U b := by
  simp [reflect,qSign_neg]

lemma reflect_row (U : Q2) (h : qubitUnitary U) (b a : Bool) :
    ∑ c,reflect U b a c*conj (U b c)=conj (U b a) := by
  have hh : reflect U b*Uᴴ=Uᴴ*qSign b := by
    unfold reflect
    rw [Matrix.mul_assoc _ U Uᴴ,h.2,mul_one]
  have he := congrArg (fun A : Q2 => A a b) hh
  simpa [Matrix.mul_apply (M:=reflect U b),Matrix.conjTranspose_apply,qSign,rd,Matrix.mul_diagonal] using he

variable {n : ℕ}
abbrev Lab (n : ℕ) := Fin n×Bool

def block2 (A : Fin n→Q2) : Sq (Lab n) :=
  fun x y => if x.1=y.1 then A x.1 x.2 y.2 else 0

lemma block2_mul_left (A : Fin n→Q2) (X : Sq (Lab n)) (i j : Fin n) (b c : Bool) :
    (block2 A*X) (i,b) (j,c)=∑ a,A i b a*X (i,a) (j,c) := by
  simp [block2,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul]

lemma block2_mul_right (A : Fin n→Q2) (X : Sq (Lab n)) (i j : Fin n) (b c : Bool) :
    (X*block2 A) (i,b) (j,c)=∑ a,X (i,b) (j,a)*A j a c := by
  simp [block2,Matrix.mul_apply,Fintype.sum_prod_type,mul_ite]

lemma block2_mul (A B : Fin n→Q2) :
    block2 A*block2 B=block2 (fun i => A i*B i) := by
  ext ⟨i,b⟩ ⟨j,c⟩
  rw [block2_mul_left]
  by_cases h:i=j <;> simp [block2,h,Matrix.mul_apply]

lemma block2_one : (block2 (fun _ : Fin n => (1:Q2)))=1 := by
  ext ⟨i,b⟩ ⟨j,c⟩
  by_cases h:i=j <;> simp [block2,h,Matrix.one_apply,Prod.ext_iff]

lemma block2_h (A : Fin n→Q2) : (block2 A)ᴴ=block2 (fun i => (A i)ᴴ) := by
  ext ⟨i,b⟩ ⟨j,c⟩
  by_cases h:i=j <;> simp [block2,Matrix.conjTranspose_apply,h,Ne.symm]

lemma block2_neg (A : Fin n→Q2) : block2 (fun i=>-A i)=-block2 A := by
  ext ⟨i,b⟩ ⟨j,c⟩
  by_cases h:i=j <;> simp [block2,h]

def Rsite (t : QTree n) (z : Bits n) (i : Fin n) : Q2 :=
  reflect (t.local z i) (z i)

def Dlabel (t : QTree n) (z : Bits n) : Sq (Lab n) :=
  block2 (Rsite t z)

lemma Dlabel_h (t : QTree n) (z : Bits n) : (Dlabel t z)ᴴ=Dlabel t z := by
  unfold Dlabel
  rw [block2_h]
  congr 1
  ext i : 1
  exact reflect_h _ _

lemma Dlabel_sq (t : QTree n) (ht : t.Good) (z : Bits n) :
    Dlabel t z*Dlabel t z=1 := by
  unfold Dlabel
  rw [block2_mul]
  have hh (i : Fin n) : Rsite t z i*Rsite t z i=1 :=
    reflect_sq _ (t.local_good ht z i) _
  simp_rw [hh,block2_one]

lemma Dlabel_neg (t : QTree n) (hsym : t.opp=t) (z : Bits n) :
    Dlabel t (negBits z)=-Dlabel t z := by
  have hsite (i : Fin n) : Rsite t (negBits z) i=-Rsite t z i := by
    have h := t.local_opp z i
    rw [hsym] at h
    simp [Rsite,h,reflect_neg]
  unfold Dlabel
  rw [← block2_neg]
  congr 1
  funext i
  exact hsite i

def flipAt (z : Bits n) (k : Fin n) : Bits n := fun j => if j=k then !z j else z j

@[simp] lemma flipAt_self (z : Bits n) (k : Fin n) : flipAt z k k= !z k := by simp [flipAt]
@[simp] lemma flipAt_other (z : Bits n) (k j : Fin n) (h : j≠k) : flipAt z k j=z j := by simp [flipAt,h]
@[simp] lemma flipAt_flipAt (z : Bits n) (k : Fin n) : flipAt (flipAt z k) k=z := by
  ext j
  by_cases h:j=k <;> simp [flipAt,h]

def flipEquiv (k : Fin n) : Bits n ≃ Bits n where
  toFun z := flipAt z k
  invFun z := flipAt z k
  left_inv z := flipAt_flipAt z k
  right_inv z := flipAt_flipAt z k

def negEquiv : Bits n ≃ Bits n where
  toFun := negBits
  invFun := negBits
  left_inv := negBits_negBits
  right_inv := negBits_negBits

lemma local_flip (t : QTree n) (z : Bits n) (i k : Fin n) (hi : i.val≤k.val) :
    t.local (flipAt z k) i=t.local z i := by
  apply t.local_prefix
  intro j hj
  apply flipAt_other
  intro he
  subst j
  exact (not_lt_of_ge hi) hj

lemma Rsite_flip (t : QTree n) (z : Bits n) (i k : Fin n) (hi : i.val≤k.val) :
    Rsite t (flipAt z k) i= if i=k then -Rsite t z i else Rsite t z i := by
  unfold Rsite
  rw [local_flip t z i k hi]
  by_cases h:i=k
  · subst i
    simp [reflect_neg]
  · simp [h,flipAt_other]

#print axioms Dlabel_sq
#print axioms Dlabel_neg
end
end SpinEntropy
