import EcclesConj1Counterexample
import Mathlib.Data.Fin.Embedding
import Lean.Elab.Tactic.Omega

/-! Source-only infinite amplification of the literal seven-set
counterexample. Every step inserts one free *least significant* bit;
the colex initial segment and rooted subfamilies lift by the same map. -/
namespace EcclesConj1
open Finset
open scoped BigOperators
variable {n : ℕ}

def high (A : Finset (Fin n)) : Finset (Fin (n+1)) := A.map (Fin.succEmb n)
def highWith0 (A : Finset (Fin n)) : Finset (Fin (n+1)) := insert 0 (high A)
def project (X : Finset (Fin (n+1))) : Finset (Fin n) :=
  univ.filter (fun i=>i.succ∈X)
def liftOne (B : Family n) : Family (n+1) := B.image high ∪ B.image highWith0

@[simp] theorem zero_not_high (A : Finset (Fin n)) : (0:Fin (n+1))∉high A := by
  simp [high,Finset.mem_map]
@[simp] theorem succ_mem_high {A : Finset (Fin n)} {i : Fin n} : i.succ∈high A ↔ i∈A := by
  simp [high,Finset.mem_map]
@[simp] theorem succ_mem_highWith0 {A : Finset (Fin n)} {i : Fin n} : i.succ∈highWith0 A ↔ i∈A := by
  simp [highWith0]
@[simp] theorem project_mem {X : Finset (Fin (n+1))} {i : Fin n} : i∈project X ↔ i.succ∈X := by
  simp [project]
@[simp] theorem project_high (A : Finset (Fin n)) : project (high A)=A := by ext i;simp
@[simp] theorem project_highWith0 (A : Finset (Fin n)) : project (highWith0 A)=A := by ext i;simp

private theorem decomposition (X : Finset (Fin (n+1))) :
    X=high (project X) ∨ X=highWith0 (project X) := by
  by_cases h : (0:Fin (n+1))∈X
  · right
    ext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [h,highWith0]
    · simp
  · left
    ext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [h]
    · simp

theorem lift_mem {B : Family n} {X : Finset (Fin (n+1))} : X∈liftOne B ↔ project X∈B := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with hx|hx
    · obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hx
      simpa using hA
    · obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hx
      simpa using hA
  · intro h
    rcases decomposition X with hh|hh
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨project X,h,hh.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨project X,h,hh.symm⟩)

private theorem high_inj : Function.Injective (@high n) := by
  intro A C hh
  simpa using congrArg project hh
private theorem high0_inj : Function.Injective (@highWith0 n) := by
  intro A C hh
  simpa using congrArg project hh
private theorem lift_disjoint (B : Family n) : Disjoint (B.image high) (B.image highWith0) := by
  rw [Finset.disjoint_left]
  intro X hx hy
  obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨C,_,hc⟩ := Finset.mem_image.mp hy
  have hc0 : (0:Fin (n+1))∈high A := by rw [←hc];simp [highWith0]
  exact zero_not_high A hc0

theorem lift_card (B : Family n) : (liftOne B).card=2*B.card := by
  rw [liftOne,Finset.card_union_of_disjoint (lift_disjoint B),
    Finset.card_image_of_injective _ high_inj,Finset.card_image_of_injective _ high0_inj]
  omega

@[simp] theorem high_card (A : Finset (Fin n)) : (high A).card=A.card := by simp [high]
@[simp] theorem high0_card (A : Finset (Fin n)) : (highWith0 A).card=A.card+1 := by
  rw [highWith0,Finset.card_insert_of_notMem (zero_not_high A),high_card]

theorem lift_weight (B : Family n) : weight (liftOne B)=2*weight B+B.card := by
  unfold liftOne weight
  rw [Finset.sum_union (lift_disjoint B),
    Finset.sum_image (fun _ _ _ _ h=>high_inj h),
    Finset.sum_image (fun _ _ _ _ h=>high0_inj h)]
  simp only [high_card,high0_card]
  rw [Finset.sum_add_distrib]
  simp
  omega

@[simp] theorem project_empty : project (∅:Finset (Fin (n+1)))=∅ := by ext i;simp
@[simp] theorem project_singleton0 : project ({0}:Finset (Fin (n+1)))=∅ := by ext i;simp

theorem lift_no_empty {B : Family n} (h : ∅∉B) : ∅∉liftOne B := by simpa [lift_mem] using h

private theorem projection_mono {X Y : Finset (Fin (n+1))} (h : X⊆Y) : project X⊆project Y := by
  intro i hi
  exact project_mem.mpr (h (project_mem.mp hi))
private theorem high_project_sub (X : Finset (Fin (n+1))) : high (project X)⊆X := by
  intro i hi
  refine Fin.cases ?_ (fun j=>?_) i hi
  · simp
  · simp

theorem lift_root_succ {B : Family n} {X : Finset (Fin (n+1))} {i : Fin n} :
    RootAt (liftOne B) X i.succ ↔ RootAt B (project X) i := by
  constructor
  · intro h
    refine ⟨project_mem.mpr h.1,?_⟩
    intro Y hY hi
    have hs : high Y⊆X :=
      (Finset.map_subset_map.mpr hY : high Y⊆high (project X)).trans (high_project_sub X)
    have hh := h.2 (high Y) hs (succ_mem_high.mpr hi)
    simpa [lift_mem] using hh
  · intro h
    refine ⟨project_mem.mp h.1,?_⟩
    intro Y hY hi
    exact lift_mem.mpr (h.2 _ (projection_mono hY) (project_mem.mpr hi))

theorem lift_zero_not_root {B : Family n} (hB : ∅∉B) (X : Finset (Fin (n+1))) :
    ¬RootAt (liftOne B) X 0 := by
  intro h
  have hmem := h.2 {0} (Finset.singleton_subset_iff.mpr h.1) (by simp)
  exact hB (by simpa [lift_mem] using hmem)

theorem lift_rooted {B : Family n} (hB : SimplyRooted B) (h0 : ∅∉B) : SimplyRooted (liftOne B) := by
  intro X hX _
  have hp := lift_mem.mp hX
  have hn : (project X).Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun e=>h0 (e ▸ hp))
  obtain ⟨i,hi⟩ := hB _ hp hn
  exact ⟨i.succ,lift_root_succ.mpr hi⟩

theorem lift_rootFamily (B : Family n) (i : Fin n) :
    rootFamily (liftOne B) i.succ=liftOne (rootFamily B i) := by
  ext X
  simp [rootFamily,lift_mem,lift_root_succ]

theorem lift_zero_count {B : Family n} (h0 : ∅∉B) :
    rootFamily (liftOne B) 0=∅ := by
  ext X
  simp [rootFamily,lift_zero_not_root h0]

theorem lift_maxRootCount {B : Family n} (h0 : ∅∉B) :
    maxRootCount (liftOne B)=2*maxRootCount B := by
  apply Nat.le_antisymm
  · unfold maxRootCount
    apply Finset.sup_le
    intro i _
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [lift_zero_count h0]
    · rw [lift_rootFamily,lift_card]
      exact Nat.mul_le_mul_left 2 (Finset.le_sup (f:=fun j : Fin n=>(rootFamily B j).card) (Finset.mem_univ j))
  · have hb : maxRootCount B≤(maxRootCount (liftOne B))/2 := by
      unfold maxRootCount
      apply Finset.sup_le
      intro j _
      have hh := Finset.le_sup (f:=fun i : Fin (n+1)=>(rootFamily (liftOne B) i).card) (Finset.mem_univ j.succ)
      rw [lift_rootFamily,lift_card] at hh
      omega
    omega

theorem binary_high (A : Finset (Fin n)) : binaryCode (high A)=2*binaryCode A := by
  unfold binaryCode high
  rw [Finset.sum_map]
  simp only [Fin.coe_succEmb,Fin.val_succ,pow_succ]
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,ih,Nat.mul_add,Nat.mul_comm (2^i.val) 2]

theorem binary_highWith0 (A : Finset (Fin n)) : binaryCode (highWith0 A)=2*binaryCode A+1 := by
  unfold highWith0 binaryCode
  rw [Finset.sum_insert (zero_not_high A)]
  change 1+binaryCode (high A)=2*binaryCode A+1
  rw [binary_high]
  omega

theorem lift_colex (m : ℕ) : liftOne (colexInitial n m)=colexInitial (n+1) (2*m) := by
  ext X
  simp only [lift_mem,colexInitial,Finset.mem_filter,Finset.mem_univ,true_and]
  rcases decomposition X with e|e
  · rw [e,binary_high]
    simp only [project_high]
    omega
  · rw [e,binary_highWith0]
    simp only [project_highWith0]
    omega

/-- Adding c free low coordinates to the seven-set witness. -/
def amplified : (c : ℕ)→Family (4+c)
  | 0=>witness
  | c+1=>liftOne (amplified c)

theorem amplified_no_empty (c : ℕ) : ∅∉amplified c := by
  induction c with
  | zero=>decide +kernel
  | succ c ih=>exact lift_no_empty ih

theorem amplified_rooted (c : ℕ) : SimplyRooted (amplified c) := by
  induction c with
  | zero=>exact witness_rooted
  | succ c ih=>exact lift_rooted ih (amplified_no_empty c)

theorem amplified_card (c : ℕ) : (amplified c).card=7*2^c := by
  induction c with
  | zero=>simpa [amplified] using witness_card
  | succ c ih=>rw [amplified,lift_card,ih,pow_succ];omega

theorem amplified_colex_card (c : ℕ) :
    (colexInitial (4+c) (amplified c).card).card=(amplified c).card := by
  induction c with
  | zero=>rw [amplified,witness_card,witness_colex_literal];decide +kernel
  | succ c ih=>
    change (colexInitial ((4+c)+1) (liftOne (amplified c)).card).card=(liftOne (amplified c)).card
    rw [lift_card,←lift_colex,lift_card,ih]

theorem amplified_violation_exact (c : ℕ) :
    weight (amplified c)=weight (colexInitial (4+c) (amplified c).card)+maxRootCount (amplified c)+2^c := by
  induction c with
  | zero=>simp [amplified,witness_weight,witness_colex_weight,witness_max_root]
  | succ c ih=>
    change weight (liftOne (amplified c))=weight (colexInitial ((4+c)+1) (liftOne (amplified c)).card)+maxRootCount (liftOne (amplified c))+2^(c+1)
    rw [lift_weight,lift_card,←lift_colex,lift_weight,lift_maxRootCount (amplified_no_empty c),ih,pow_succ,amplified_colex_card c]
    omega

#print axioms amplified_rooted
#print axioms amplified_card
#print axioms amplified_violation_exact
end EcclesConj1
