module

public import CausalProof.BoxFinite
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section


/-! The actual mixed-radix carry wiring of consecutive resource boxes.
Its only possible modular error after reducing to the target alphabet
is the unique global rollover history. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SameOrderBox
variable {d : ℕ → ℕ} [∀ j, NeZero (d j)]

def radixRank (d : ℕ → ℕ) : {n : ℕ} → History d n → ℕ
  | 0, _ => 0
  | n+1, a => radixRank d a.1+capacity d n*a.2.val

theorem radixRank_lt {n : ℕ} (a : History d n) :
    radixRank d a < capacity d n := by
  induction n with
  | zero => simp [radixRank]
  | succ n ih =>
    change radixRank d a.1+capacity d n*a.2.val < capacity d n*d n
    calc
      _ < capacity d n+capacity d n*a.2.val := Nat.add_lt_add_right (ih a.1) _
      _ = capacity d n*(a.2.val+1) := by rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (by have := ZMod.val_lt a.2; omega)

theorem radixRank_injective (d : ℕ → ℕ) [∀ j, NeZero (d j)] (n : ℕ) :
    Function.Injective (@radixRank d n) := by
  induction n with
  | zero =>
    intro a b _
    cases a
    cases b
    rfl
  | succ n ih =>
    intro a b h
    change radixRank d a.1+capacity d n*a.2.val =
      radixRank d b.1+capacity d n*b.2.val at h
    have hm := congrArg (fun t : ℕ => t % capacity d n) h
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (radixRank_lt a.1),
      Nat.mod_eq_of_lt (radixRank_lt b.1)] at hm
    have hp : a.1=b.1 := ih hm
    rw [hp] at h
    have hv := Nat.eq_of_mul_eq_mul_left (capacity_pos d n) (Nat.add_left_cancel h)
    exact Prod.ext hp ((ZMod.val_injective (d n)) hv)

def radixFin (d : ℕ → ℕ) [∀ j, NeZero (d j)] (n : ℕ) :
    History d n → Fin (capacity d n) :=
  fun a => ⟨radixRank d a,radixRank_lt a⟩

theorem radixFin_bijective (d : ℕ → ℕ) [∀ j, NeZero (d j)] (n : ℕ) :
    Function.Bijective (radixFin d n) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨fun a b h => radixRank_injective d n (congrArg Fin.val h),?_⟩
  rw [history_card,Fintype.card_fin]

/-- The least significant box is used first. Alice propagates the carry
only when all her earlier digits are maximal. Bob may input y every
time; a zero Alice input stops the carry. -/
def carryA (d : ℕ → ℕ) : Inputs d :=
  fun x n a => x && decide (radixRank d a+1=capacity d n)

def carryB (d : ℕ → ℕ) : Inputs d := fun y _ _ => y

def carryMap (d : ℕ → ℕ) (x y : Bool) : PrefixShift d :=
  wiring d (carryA d) (carryB d) x y

theorem carry_other_inputs (x y : Bool) (hxy : (x && y) = false)
    (n : ℕ) (a : History d n) :
    (carryMap d x y).apply n a = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases a with ⟨a,z⟩
    change (wiring d (carryA d) (carryB d) x y).apply (n+1) (a,z) = (a,z)
    rw [wire_step]
    change ((carryMap d x y).apply n a,
      z+bitProduct (carryA d x n a) y (d n))=(a,z)
    rw [ih]
    have h0 : bitProduct (carryA d x n a) y (d n) = 0 := by
      cases x <;> cases y <;> simp [carryA,bitProduct] at hxy ⊢
    rw [h0,add_zero]

/-- Exact carry in mixed radices; the two branches are ordinary increment
and the single rollover respectively. -/
theorem carry11 (hd : ∀ j, 2≤d j) (n : ℕ) (a : History d n) :
    (radixRank d ((carryMap d true true).apply n a) = radixRank d a+1 ∧
      radixRank d a+1<capacity d n) ∨
    (radixRank d ((carryMap d true true).apply n a)=0 ∧
      radixRank d a+1=capacity d n) := by
  induction n with
  | zero => right; exact ⟨rfl,rfl⟩
  | succ n ih =>
    rcases a with ⟨a,z⟩
    let p := capacity d n
    let u := radixRank d a
    let b := (carryMap d true true).apply n a
    have hP : 0<p := capacity_pos d n
    have hz : z.val<d n := ZMod.val_lt z
    have hstep : (carryMap d true true).apply (n+1) (a,z) =
        (b,z+bitProduct (carryA d true n a) true (d n)) := rfl
    rw [hstep]
    change (radixRank d b+p*(z+bitProduct (carryA d true n a) true (d n)).val =
        (u+p*z.val)+1 ∧ (u+p*z.val)+1<p*d n) ∨
      (radixRank d b+p*(z+bitProduct (carryA d true n a) true (d n)).val=0 ∧
        (u+p*z.val)+1=p*d n)
    rcases ih a with ⟨hinc,hlt⟩|⟨hzero,heq⟩
    · change radixRank d b=u+1 at hinc
      change u+1<p at hlt
      have hbit : bitProduct (carryA d true n a) true (d n)=0 := by
        have hn : u+1≠p:=ne_of_lt hlt
        change bitProduct (true && decide (u+1=p)) true (d n)=0
        simp [bitProduct,hn]
      rw [hinc,hbit,add_zero]
      left
      refine ⟨by omega,?_⟩
      calc
        _ = (u+1)+p*z.val := by omega
        _ < p+p*z.val := Nat.add_lt_add_right hlt _
        _ = p*(z.val+1) := by rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    · change radixRank d b=0 at hzero
      change u+1=p at heq
      have hbit : bitProduct (carryA d true n a) true (d n)=1 := by
        change bitProduct (true && decide (u+1=p)) true (d n)=1
        simp [bitProduct,heq]
      have hval : (z+1).val=(z.val+1)%d n := by
        have hone : (1:ℕ)<d n := by have := hd n; omega
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hone]
      rw [hzero,hbit,hval,zero_add]
      have ha : u+p*z.val+1 = p*(z.val+1) := by
        rw [Nat.mul_add,Nat.mul_one]
        omega
      by_cases hz' : z.val+1<d n
      · rw [Nat.mod_eq_of_lt hz',ha]
        exact Or.inl ⟨rfl,Nat.mul_lt_mul_of_pos_left hz' hP⟩
      · have he : z.val+1=d n :=by omega
        rw [he,Nat.mod_self,Nat.mul_zero,ha,he]
        exact Or.inr ⟨rfl,rfl⟩

def carryProtocol (d : ℕ → ℕ) (e n : ℕ) : FiniteProtocol d e n where
  inputA := carryA d
  inputB := carryB d
  outputA := fun _ a => (radixRank d a : ZMod e)
  outputB := fun _ b => (radixRank d b : ZMod e)

theorem carry_support_of_dvd {e n : ℕ} (hd : ∀ j, 2≤d j)
    (hdiv : e ∣ capacity d n) :
    finiteSupport (carryProtocol d e n) := by
  intro x y a
  change (radixRank d ((carryMap d x y).apply n a) : ZMod e) =
    (radixRank d a : ZMod e)+bitProduct x y e
  by_cases hxy : (x && y) = true
  · have hx : x=true := by cases x <;> simp_all
    have hy : y=true := by cases y <;> simp_all
    subst x; subst y
    rcases carry11 hd n a with ⟨h,_⟩|⟨h,he⟩
    · rw [h,Nat.cast_succ]; rfl
    · rw [h,Nat.cast_zero,bitProduct]
      have hz : (capacity d n : ZMod e)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
      have heR := congrArg (fun k : ℕ => (k:ZMod e)) he
      rw [Nat.cast_succ,hz] at heR
      exact heR.symm
  · have hh : (x && y) = false :=by cases x <;> cases y <;> simp_all
    rw [carry_other_inputs x y hh n a,bitProduct,hh]
    simp

theorem carry_bad11_iff {e n : ℕ} (hd : ∀ j, 2≤d j)
    (hdiv : ¬ e ∣ capacity d n) (a : History d n) :
    ((radixRank d ((carryMap d true true).apply n a) : ZMod e) ≠
      (radixRank d a : ZMod e)+1) ↔
      radixRank d a+1=capacity d n := by
  rcases carry11 hd n a with ⟨h,hlt⟩|⟨h,he⟩
  · rw [h,Nat.cast_succ]
    simp only [ne_self_iff_false, false_iff]
    exact ne_of_lt hlt
  · rw [h,Nat.cast_zero,he]
    have hz : (capacity d n : ZMod e)≠0 :=
      fun h => hdiv ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have heR := congrArg (fun k : ℕ => (k:ZMod e)) he
    rw [Nat.cast_succ] at heR
    simpa [heR,ne_comm] using hz

theorem carry_unique_rollover {n : ℕ} :
    ∃ a : History d n, ∀ b : History d n,
      radixRank d b+1=capacity d n ↔ b=a := by
  let last : Fin (capacity d n) := ⟨capacity d n-1,by have := capacity_pos d n;omega⟩
  obtain ⟨a,ha⟩ := (radixFin_bijective d n).2 last
  have hv := congrArg Fin.val ha
  change radixRank d a=capacity d n-1 at hv
  have hp := capacity_pos d n
  refine ⟨a,fun b=>⟨?_,?_⟩⟩
  · intro hb
    apply radixRank_injective d n
    omega
  · rintro rfl
    omega

theorem carry_badTotal_exact {e n : ℕ} (hd : ∀ j, 2≤d j) :
    badTotal (carryProtocol d e n) = if e ∣ capacity d n then 0 else 1 := by
  classical
  by_cases hdiv : e ∣ capacity d n
  · have hP := carry_support_of_dvd hd hdiv
    have h0 : ∀ x y, badSet (carryProtocol d e n) x y=∅ := by
      intro x y
      ext a
      have hlegal := hP x y a
      simp [badSet,hlegal]
    simp [badTotal,h0,hdiv]
  · obtain ⟨last,hlast⟩ := carry_unique_rollover (d:=d) (n:=n)
    have h11 : badSet (carryProtocol d e n) true true={last} := by
      ext a
      simp only [badSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      change (((radixRank d ((carryMap d true true).apply n a):ZMod e) ≠
        (radixRank d a:ZMod e)+1) ↔ a=last)
      rw [carry_bad11_iff hd hdiv,hlast]
    have h0 : ∀ x y : Bool, (x && y) = false →
        badSet (carryProtocol d e n) x y=∅ := by
      intro x y hh
      ext a
      have hlegal : (carryProtocol d e n).outputB y ((finiteMap (carryProtocol d e n) x y).apply n a) =
          (carryProtocol d e n).outputA x a + bitProduct x y e := by
        change (radixRank d ((carryMap d x y).apply n a):ZMod e) =
          (radixRank d a:ZMod e)+bitProduct x y e
        rw [carry_other_inputs x y hh n a,bitProduct,hh]
        simp
      simp [badSet,hlegal]
    rw [badTotal,h0 false false rfl,h0 false true rfl,h0 true false rfl,h11]
    simp [hdiv]

theorem carry_average_error_exact {e n : ℕ} (hd : ∀ j, 2≤d j) :
    averageBad (carryProtocol d e n) =
      if e ∣ capacity d n then 0 else 1/(4*(capacity d n:ℚ)) := by
  unfold averageBad
  rw [carry_badTotal_exact hd]
  split <;> simp_all

/-- The exact finite support-error optimum, attained by literal carry. -/
theorem finite_optimal_error {e n : ℕ} (hd : ∀ j, 2≤d j) :
    (∀ P : FiniteProtocol d e n,
      (if e ∣ capacity d n then 0 else 1/(4*(capacity d n:ℚ))) ≤ averageBad P) ∧
    (∃ P : FiniteProtocol d e n,
      averageBad P=(if e ∣ capacity d n then 0 else 1/(4*(capacity d n:ℚ)))) := by
  refine ⟨?_,⟨carryProtocol d e n,carry_average_error_exact hd⟩⟩
  intro P
  split
  · unfold averageBad; positivity
  · rename_i hdiv
    exact finite_average_error_lower P hdiv

#print axioms carry11
#print axioms finite_optimal_error
end SameOrderBox
