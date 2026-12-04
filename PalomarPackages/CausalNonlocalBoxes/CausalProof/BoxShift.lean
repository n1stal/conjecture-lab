module

public import CausalProof.BoxHistory

@[expose] public section


/-! A shift at level n is an actual triangular translation on consecutive
nonlocal-box histories. Composition and inversion retain that form. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SameOrderBox

@[reducible] def Shift (d : ℕ → ℕ) : ℕ → Type
  | 0 => Unit
  | n+1 => Shift d n × (History d n → ZMod (d n))

def run (d : ℕ → ℕ) : {n : ℕ} → Shift d n → History d n → History d n
  | 0, _, a => a
  | n+1, T, a => (run d T.1 a.1, a.2 + T.2 a.1)

def identity (d : ℕ → ℕ) : (n : ℕ) → Shift d n
  | 0 => ()
  | n+1 => (identity d n, fun _ => 0)

/-- comp S T means first T, then S. -/
def comp (d : ℕ → ℕ) : {n : ℕ} → Shift d n → Shift d n → Shift d n
  | 0, _, _ => ()
  | n+1, S, T => (comp d S.1 T.1, fun a => T.2 a + S.2 (run d T.1 a))

def inverse (d : ℕ → ℕ) : {n : ℕ} → Shift d n → Shift d n
  | 0, _ => ()
  | n+1, T => (inverse d T.1, fun a => -T.2 (run d (inverse d T.1) a))

@[simp] theorem run_identity (d : ℕ → ℕ) {n : ℕ} (a : History d n) :
    run d (identity d n) a = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases a with ⟨a,z⟩
    change (run d (identity d n) a, z+0) = (a,z)
    rw [ih, add_zero]

theorem run_comp (d : ℕ → ℕ) {n : ℕ} (S T : Shift d n) (a : History d n) :
    run d (comp d S T) a = run d S (run d T a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (run d (comp d S.1 T.1) a.1, a.2+(T.2 a.1+S.2 (run d T.1 a.1))) =
      (run d S.1 (run d T.1 a.1), (a.2+T.2 a.1)+S.2 (run d T.1 a.1))
    rw [ih, add_assoc]

@[simp] theorem run_inverse_left (d : ℕ → ℕ) {n : ℕ} (T : Shift d n)
    (a : History d n) : run d (inverse d T) (run d T a) = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (run d (inverse d T.1) (run d T.1 a.1),
      (a.2+T.2 a.1) + -T.2 (run d (inverse d T.1) (run d T.1 a.1))) = a
    simp only [ih, add_assoc, add_neg_cancel, add_zero, Prod.eta]

@[simp] theorem run_inverse_right (d : ℕ → ℕ) {n : ℕ} (T : Shift d n)
    (a : History d n) : run d T (run d (inverse d T) a) = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (run d T.1 (run d (inverse d T.1) a.1),
      (a.2 + -T.2 (run d (inverse d T.1) a.1)) + T.2 (run d (inverse d T.1) a.1)) = a
    simp only [ih, add_assoc, neg_add_cancel, add_zero, Prod.eta]

def shiftEquiv (d : ℕ → ℕ) {n : ℕ} (T : Shift d n) :
    History d n ≃ History d n where
  toFun := run d T
  invFun := run d (inverse d T)
  left_inv := run_inverse_left d T
  right_inv := run_inverse_right d T

theorem run_injective (d : ℕ → ℕ) {n : ℕ} (T : Shift d n) :
    Function.Injective (run d T) := (shiftEquiv d T).injective

/-- All powers of a triangular translation have a last-digit translation,
with the power of its prefix map as their prefix. -/
theorem iterate_form (d : ℕ → ℕ) {n : ℕ} (T : Shift d (n+1)) (k : ℕ) :
    ∃ c : History d n → ZMod (d n), ∀ (a : History d n) (z : ZMod (d n)),
      ((run d T)^[k]) (a,z) = (((run d T.1)^[k]) a,z+c a) := by
  induction k with
  | zero => exact ⟨fun _ => 0, fun a z => by simp⟩
  | succ k ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨fun a => c a + T.2 (((run d T.1)^[k]) a), ?_⟩
    intro a z
    rw [Function.iterate_succ_apply', hc a z, Function.iterate_succ_apply']
    change (run d T.1 (((run d T.1)^[k]) a),
      (z+c a)+T.2 (((run d T.1)^[k]) a)) = _
    rw [add_assoc]

/-- The order of every prefix triangular translation divides the exact
product of resource alphabet sizes. -/
theorem shift_exponent (d : ℕ → ℕ) {n : ℕ} (T : Shift d n) (a : History d n) :
    ((run d T)^[capacity d n]) a = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨c,hc⟩ := iterate_form d T (capacity d n)
    have hp : ∀ (b : History d n) (z : ZMod (d n)),
        ((run d T)^[capacity d n]) (b,z) = (b,z+c b) := by
      intro b z
      rw [hc b z, ih]
    have hpow : ∀ k (b : History d n) (z : ZMod (d n)),
        ((((run d T)^[capacity d n])^[k]) (b,z)) = (b,z+(k : ZMod (d n))*c b) := by
      intro k
      induction k with
      | zero => intro b z; simp
      | succ k hk =>
        intro b z
        rw [Function.iterate_succ_apply', hk b z, hp]
        simp only [Nat.cast_succ, add_mul, one_mul, add_assoc]
    rcases a with ⟨a,z⟩
    change ((run d T)^[capacity d n*d n]) (a,z) = (a,z)
    rw [Function.iterate_mul, hpow, ZMod.natCast_self, zero_mul, add_zero]

/-- A compatible sequence of genuine triangular maps, not an abstract
unconstrained permutation at each level. -/
structure PrefixShift (d : ℕ → ℕ) where
  map : (n : ℕ) → Shift d n
  compatible : ∀ n (a : History d n) (z : ZMod (d n)),
    (run d (map (n+1)) (a,z)).1 = run d (map n) a

namespace PrefixShift
variable {d : ℕ → ℕ}

def apply (T : PrefixShift d) (n : ℕ) : History d n → History d n := run d (T.map n)

theorem apply_extends (T : PrefixShift d) {n m : ℕ} {a : History d n}
    {b : History d m} (h : Extends d n m a b) :
    Extends d n m (T.apply n a) (T.apply m b) := by
  induction h with
  | refl => exact .refl _
  | @step m a b h z ih =>
    have hp : (T.apply (m+1) (b,z)).1 = T.apply m b := T.compatible m b z
    have hi : Extends d n m (T.apply n a) (T.apply (m+1) (b,z)).1 := by
      rw [hp]
      exact ih
    have he := Extends.step hi (T.apply (m+1) (b,z)).2
    simpa only [Prod.eta] using he

def ident (d : ℕ → ℕ) : PrefixShift d where
  map := identity d
  compatible := by intro n a z; simp

def thenMap (S T : PrefixShift d) : PrefixShift d where
  map n := comp d (S.map n) (T.map n)
  compatible := by
    intro n a z
    rw [run_comp]
    have h := S.compatible n (run d (T.map (n+1)) (a,z)).1
      (run d (T.map (n+1)) (a,z)).2
    rw [Prod.eta] at h
    rw [h, T.compatible, ← run_comp]

@[simp] theorem apply_ident (a : History d n) :
    (ident d).apply n a = a := run_identity d a

theorem apply_thenMap (S T : PrefixShift d) (a : History d n) :
    (thenMap S T).apply n a = S.apply n (T.apply n a) := run_comp d _ _ _

def symm (T : PrefixShift d) : PrefixShift d where
  map n := inverse d (T.map n)
  compatible := by
    intro n a z
    apply run_injective d (T.map n)
    let u := run d (inverse d (T.map (n+1))) (a,z)
    have hp := T.compatible n u.1 u.2
    rw [Prod.eta] at hp
    change (run d (T.map (n+1)) u).1 = _ at hp
    simp only [u, run_inverse_right] at hp
    change run d (T.map n) u.1 = run d (T.map n) (run d (inverse d (T.map n)) a)
    rw [run_inverse_right, ← hp]

@[simp] theorem apply_symm_left (T : PrefixShift d) (a : History d n) :
    T.symm.apply n (T.apply n a) = a := run_inverse_left d _ _
@[simp] theorem apply_symm_right (T : PrefixShift d) (a : History d n) :
    T.apply n (T.symm.apply n a) = a := run_inverse_right d _ _

def power (T : PrefixShift d) : ℕ → PrefixShift d
  | 0 => ident d
  | k+1 => thenMap T (power T k)

theorem apply_power (T : PrefixShift d) (k : ℕ) (a : History d n) :
    (T.power k).apply n a = ((T.apply n)^[k]) a := by
  induction k with
  | zero => simp [power]
  | succ k ih => rw [power, apply_thenMap, ih, Function.iterate_succ_apply']

theorem apply_exponent (T : PrefixShift d) (a : History d n) :
    (T.power (capacity d n)).apply n a = a := by
  rw [apply_power]
  exact shift_exponent d (T.map n) a

end PrefixShift
#print axioms shift_exponent
end SameOrderBox
