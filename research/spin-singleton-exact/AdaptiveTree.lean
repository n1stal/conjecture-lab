import TwoBalance
import Mathlib.Data.Fin.Tuple.Basic
open Matrix Finset Filter Set
open scoped BigOperators ComplexConjugate ComplexOrder Topology
namespace SpinEntropy
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000
abbrev Bits (n : ℕ) := Fin n→Bool

def negBits {n : ℕ} (z : Bits n) : Bits n := fun i => !(z i)

@[simp] lemma negBits_apply {n : ℕ} (z : Bits n) (i : Fin n) : negBits z i = !(z i) := rfl
@[simp] lemma tail_negBits {n : ℕ} (z : Bits (n+1)) :
    Fin.tail (negBits z) = negBits (Fin.tail z) := rfl
@[simp] lemma negBits_negBits {n : ℕ} (z : Bits n) : negBits (negBits z)=z := by ext i; simp

theorem sumBitsCons {R : Type*} [AddCommMonoid R] {n : ℕ} (f : Bits (n+1)→R) :
    (∑ x,f x) = ∑ b : Bool,∑ y : Bits n,f (Fin.cons b y) := by
  let e : Bool × Bits n ≃ Bits (n+1) := Fin.consEquiv (fun _ => Bool)
  calc
    ∑ x,f x = ∑ z : Bool×Bits n,f (Fin.cons z.1 z.2) :=
      (Fintype.sum_equiv e _ f (fun _ => rfl)).symm
    _ = _ := by rw [Fintype.sum_prod_type]

inductive QTree : ℕ→Type
  | leaf : QTree 0
  | node {n : ℕ} (U : Q2) (lo hi : QTree n) : QTree (n+1)

def QTree.opp : {n : ℕ}→QTree n→QTree n
  | _,.leaf => .leaf
  | _,.node U lo hi => .node U hi.opp lo.opp

def QTree.Good : {n : ℕ}→QTree n→Prop
  | _,.leaf => True
  | _,.node U lo hi => qubitUnitary U ∧ lo.Good ∧ hi.Good

@[simp] lemma QTree.opp_opp {n : ℕ} (t : QTree n) : t.opp.opp=t := by
  induction t with
  | leaf => rfl
  | node U lo hi hlo hhi => simp [QTree.opp,hlo,hhi]

lemma QTree.good_opp {n : ℕ} (t : QTree n) (h : t.Good) : t.opp.Good := by
  induction t with
  | leaf => trivial
  | node U lo hi hlo hhi => exact ⟨h.1,hhi h.2.2,hlo h.2.1⟩

def QTree.local : {n : ℕ}→QTree n→Bits n→Fin n→Q2
  | _,.leaf,_,i => Fin.elim0 i
  | _,.node U lo hi,z,i => Fin.cases U (fun j =>
      (if z 0 then hi else lo).local (Fin.tail z) j) i

def QTree.coeff : {n : ℕ}→QTree n→Bits n→Bits n→ℂ
  | _,.leaf,_,_ => 1
  | _,.node U lo hi,z,x =>
      U (z 0) (x 0) * (if z 0 then hi else lo).coeff (Fin.tail z) (Fin.tail x)

@[simp] lemma QTree.local_zero {n : ℕ} (U : Q2) (lo hi : QTree n) (z : Bits (n+1)) :
    (QTree.node U lo hi).local z 0=U := rfl
@[simp] lemma QTree.local_succ {n : ℕ} (U : Q2) (lo hi : QTree n) (z : Bits (n+1)) (i : Fin n) :
    (QTree.node U lo hi).local z i.succ=
      (if z 0 then hi else lo).local (Fin.tail z) i := by simp [QTree.local]

theorem QTree.local_good {n : ℕ} (t : QTree n) (ht : t.Good) (z : Bits n) (i : Fin n) :
    qubitUnitary (t.local z i) := by
  induction t with
  | leaf => exact Fin.elim0 i
  | node U lo hi hlo hhi =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ht.1
    · rw [QTree.local_succ]
      cases h : z 0
      · simpa [h] using hlo ht.2.1 (Fin.tail z) j
      · simpa [h] using hhi ht.2.2 (Fin.tail z) j

theorem QTree.local_opp {n : ℕ} (t : QTree n) (z : Bits n) (i : Fin n) :
    t.opp.local (negBits z) i=t.local z i := by
  induction t with
  | leaf => exact Fin.elim0 i
  | node U lo hi hlo hhi =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp only [QTree.opp,QTree.local_succ,negBits_apply,tail_negBits]
      by_cases h : z 0=true
      · simpa [h] using hhi (Fin.tail z) j
      · have h0 : z 0=false := Bool.eq_false_of_not_eq_true h
        simpa [h0] using hlo (Fin.tail z) j

theorem QTree.local_prefix {n : ℕ} (t : QTree n) (z w : Bits n) (i : Fin n)
    (h : ∀ j : Fin n, j.val < i.val → z j=w j) :
    t.local z i=t.local w i := by
  induction t with
  | leaf => exact Fin.elim0 i
  | node U lo hi hlo hhi =>
    revert h
    refine Fin.cases ?_ (fun j => ?_) i
    · intro h; rfl
    · intro h
      have h0 : z 0=w 0 := h 0 (by simp)
      rw [QTree.local_succ,QTree.local_succ,h0]
      have ht : ∀ a : Fin _, a.val < j.val→Fin.tail z a=Fin.tail w a :=
        fun a ha => h a.succ (Nat.succ_lt_succ ha)
      cases hw:w 0
      · simpa [hw] using hlo (Fin.tail z) (Fin.tail w) j ht
      · simpa [hw] using hhi (Fin.tail z) (Fin.tail w) j ht

theorem QTree.coeff_product {n : ℕ} (t : QTree n) (z x : Bits n) :
    t.coeff z x = ∏ j,t.local z j (z j) (x j) := by
  induction t with
  | leaf => simp [QTree.coeff]
  | node U lo hi hlo hhi =>
    rw [Fin.prod_univ_succ,QTree.local_zero]
    simp only [QTree.coeff,QTree.local_succ]
    cases h:z 0
    · simp [h,hlo,Fin.tail]
    · simp [h,hhi,Fin.tail]

lemma qubit_inner (U : Q2) (h : qubitUnitary U) (a b : Bool) :
    ∑ c,conj (U c a)*U c b = if a=b then 1 else 0 := by
  have he := congrArg (fun Z : Q2 => Z a b) h.1
  simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] using he

theorem QTree.coeff_unitary {n : ℕ} (t : QTree n) (ht : t.Good) (x y : Bits n) :
    ∑ z,conj (t.coeff z x)*t.coeff z y=if x=y then 1 else 0 := by
  induction t with
  | leaf =>
    have he : x=y := Subsingleton.elim x y
    simp [QTree.coeff,he,Fintype.card_fun]
  | node U lo hi hlo hhi =>
    rw [sumBitsCons]
    have hs (b : Bool) :
        ∑ z : Bits _,conj ((QTree.node U lo hi).coeff (Fin.cons b z) x) *
            (QTree.node U lo hi).coeff (Fin.cons b z) y =
        (conj (U b (x 0))*U b (y 0))*(if Fin.tail x=Fin.tail y then 1 else 0) := by
      have hchild :
          ∑ z : Bits _,conj ((if b then hi else lo).coeff z (Fin.tail x))*
            (if b then hi else lo).coeff z (Fin.tail y) =
            if Fin.tail x=Fin.tail y then 1 else 0 := by
        cases b
        · simpa using hlo ht.2.1 (Fin.tail x) (Fin.tail y)
        · simpa using hhi ht.2.2 (Fin.tail x) (Fin.tail y)
      rw [← hchild,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      simp only [QTree.coeff,Fin.cons_zero,Fin.tail_cons,map_mul]
      ring
    simp_rw [hs,← Finset.sum_mul,qubit_inner _ ht.1]
    by_cases he : x 0=y 0
    · by_cases htail : Fin.tail x=Fin.tail y
      · have hxy : x=y := by
          rw [← Fin.cons_self_tail x,← Fin.cons_self_tail y,he,htail]
        simp [hxy]
      · have hxy : x≠y := fun hh => htail (congrArg Fin.tail hh)
        simp [he,htail,hxy]
    · have hxy : x≠y := fun hh => he (congrArg (fun z => z 0) hh)
      simp [he,hxy]

variable {d : Type*} [Fintype d]

def transform {n : ℕ} (t : QTree n) (A : Bits n→d→ℂ) (z : Bits n) (j : d) : ℂ :=
  ∑ x,t.coeff z x*A x j

def condReduce {n : ℕ} (U : Q2) (b : Bool) (A : Bits (n+1)→d→ℂ) (x : Bits n) (j : d) : ℂ :=
  ∑ a,U b a*A (Fin.cons a x) j

def totalMass {n : ℕ} (A : Bits n→d→ℂ) : ℝ := ∑ x,massV (A x)

def flatRows {n : ℕ} (A : Bits (n+1)→d→ℂ) (b : Bool) (x : Bits n×d) : ℂ :=
  A (Fin.cons b x.1) x.2

theorem transform_node {n : ℕ} (U : Q2) (lo hi : QTree n) (A : Bits (n+1)→d→ℂ)
    (z : Bits (n+1)) (j : d) :
    transform (.node U lo hi) A z j =
      transform (if z 0 then hi else lo) (condReduce U (z 0) A) (Fin.tail z) j := by
  unfold transform condReduce
  rw [sumBitsCons,Finset.sum_comm]
  congr 1; ext x
  rw [Finset.mul_sum]
  congr 1; ext b
  simp [QTree.coeff]
  ring

theorem transform_node_fun {n : ℕ} (U : Q2) (lo hi : QTree n) (A : Bits (n+1)→d→ℂ)
    (z : Bits (n+1)) :
    transform (.node U lo hi) A z =
      transform (if z 0 then hi else lo) (condReduce U (z 0) A) (Fin.tail z) := by
  funext j
  exact transform_node _ _ _ _ _ _

@[simp] lemma flat_mass {n : ℕ} (A : Bits (n+1)→d→ℂ) :
    mass2 (flatRows A)=totalMass A := by
  unfold mass2 massV totalMass
  rw [sumBitsCons]
  simp [Fintype.sum_prod_type,flatRows,massV]

@[simp] lemma reduce_mass {n : ℕ} (U : Q2) (b : Bool) (A : Bits (n+1)→d→ℂ) :
    massV (rowMix U (flatRows A) b)=totalMass (condReduce U b A) := by
  simp [rowMix,condReduce,totalMass,massV,Fintype.sum_prod_type,flatRows]

def QTree.Balanced {n : ℕ} (t : QTree n) (A : Bits n→d→ℂ) : Prop :=
  ∀ z,massV (transform t A z)=totalMass A/(2:ℝ)^n

theorem QTree.choose_pair {n : ℕ} (A B : Bits n→d→ℂ) :
    ∃ t : QTree n,t.Good ∧ t.Balanced A ∧ t.opp.Balanced B := by
  induction n with
  | zero =>
    refine ⟨.leaf,trivial,?_,?_⟩ <;> intro z <;>
      simp [QTree.opp,transform,QTree.coeff,totalMass,massV]
  | succ n ih =>
    obtain ⟨U,hU,hA,hB⟩ := balanced_qubit_pair (flatRows A) (flatRows B)
    simp only [flat_mass,reduce_mass] at hA hB
    obtain ⟨lo,hlo,hloA,hloB⟩ := ih (condReduce U false A) (condReduce U true B)
    obtain ⟨hi,hhi,hhiA,hhiB⟩ := ih (condReduce U true A) (condReduce U false B)
    refine ⟨.node U lo hi,⟨hU,hlo,hhi⟩,?_,?_⟩
    · intro z
      simp only [transform_node_fun,pow_succ]
      cases hz:z 0
      · simp only [hz,Bool.false_eq_true,ite_false]
        rw [hloA,hA,div_div,mul_comm (2:ℝ)]
      · simp only [hz,ite_true]
        rw [hhiA,hA,div_div,mul_comm (2:ℝ)]
    · intro z
      simp only [QTree.opp,transform_node_fun,pow_succ]
      cases hz:z 0
      · simp only [hz,Bool.false_eq_true,ite_false]
        rw [hhiB,hB,div_div,mul_comm (2:ℝ)]
      · simp only [hz,ite_true]
        rw [hloB,hB,div_div,mul_comm (2:ℝ)]

theorem QTree.choose_symmetric {n : ℕ} (A : Bits n→d→ℂ) :
    ∃ t : QTree n,t.Good ∧ t.opp=t ∧ t.Balanced A := by
  cases n with
  | zero =>
    obtain ⟨t,ht,hA,_⟩ := QTree.choose_pair A A
    cases t
    exact ⟨.leaf,ht,rfl,hA⟩
  | succ n =>
    obtain ⟨U,hU,hA,_⟩ := balanced_qubit_pair (flatRows A) (flatRows A)
    simp only [flat_mass,reduce_mass] at hA
    obtain ⟨lo,hlo,hloA,hloB⟩ := QTree.choose_pair (condReduce U false A) (condReduce U true A)
    refine ⟨.node U lo lo.opp,⟨hU,hlo,lo.good_opp hlo⟩,?_,?_⟩
    · simp [QTree.opp]
    · intro z
      simp only [transform_node_fun,pow_succ]
      cases hz:z 0
      · simp only [hz,Bool.false_eq_true,ite_false]
        rw [hloA,hA,div_div,mul_comm (2:ℝ)]
      · simp only [hz,ite_true]
        rw [hloB,hA,div_div,mul_comm (2:ℝ)]

#print axioms QTree.choose_symmetric
#print axioms QTree.coeff_unitary
end
end SpinEntropy
