module
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.NormNum
@[expose] public section

namespace BinaryOnePR
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

/-- A finite box of rational directions; the triple (5,5,5) represents
zero, all others are nonzero integer rays with coordinates in [-5,5].
Opposite representatives need not be identified. -/
abbrev Ray3 := Fin 11 × Fin 11 × Fin 11

def z3 : Ray3 := (5,5,5)
def e1 : Ray3 := (6,5,5)
def e2 : Ray3 := (5,6,5)
def e3 : Ray3 := (5,5,6)
def coord (i : Fin 11) : ℤ := (i.val : ℤ)-5
def good (v : Ray3) : Prop := v ≠ z3
def dot3 (u v : Ray3) : ℤ :=
  coord u.1 * coord v.1 +
  coord u.2.1 * coord v.2.1 +
  coord u.2.2 * coord v.2.2

instance (v : Ray3) : Decidable (good v) := inferInstanceAs (Decidable (v ≠ z3))

/-- Integer weights equal twice the marginal yes probability of a
deterministic synchronous one-PR table. -/
structure FrameLaws (w : Ray3 → ℤ) : Prop where
  bound : ∀ v, good v → 0 ≤ w v ∧ w v ≤ 2
  pair : ∀ u v, good u → good v → dot3 u v = 0 → w u + w v ≤ 2
  triple : ∀ u v z, good u → good v → good z →
    dot3 u v = 0 → dot3 u z = 0 → dot3 v z = 0 →
    w u + w v + w z = 2

def rot (v : Ray3) : Ray3 := (v.2.1,v.2.2,v.1)

theorem rot3 (v : Ray3) : rot (rot (rot v)) = v := by
  rcases v with ⟨a,b,c⟩
  rfl

theorem good_rot {v : Ray3} (h : good v) : good (rot v) := by
  intro he
  apply h
  have hh := congrArg (fun x => rot (rot x)) he
  change rot (rot (rot v)) = rot (rot z3) at hh
  rw [rot3] at hh
  exact hh

theorem dot_rot (u v : Ray3) : dot3 (rot u) (rot v) = dot3 u v := by
  unfold dot3 rot
  dsimp only
  ac_rfl

theorem frame_rot {w : Ray3 → ℤ} (h : FrameLaws w) :
    FrameLaws (fun v => w (rot v)) := by
  refine ⟨fun v hv => h.bound _ (good_rot hv), ?_, ?_⟩
  · intro u v hu hv huv
    exact h.pair _ _ (good_rot hu) (good_rot hv) (by rw [dot_rot,huv])
  · intro u v z hu hv hz huv huz hvz
    exact h.triple _ _ _ (good_rot hu) (good_rot hv) (good_rot hz)
      (by rw [dot_rot,huv]) (by rw [dot_rot,huz]) (by rw [dot_rot,hvz])

theorem le_pair_0 (a b l : ℤ) (hs : a+b≤2) (hl : l≤b) : a≤2-l := by omega
theorem le_pair_1 (a b l : ℤ) (hs : a+b≤2) (hl : l≤a) : b≤2-l := by omega
theorem le_triple_0 (a b c l m : ℤ) (hs : a+b+c=2) (hl:l≤b) (hm:m≤c) :
    a≤2-l-m := by omega
theorem le_triple_1 (a b c l m : ℤ) (hs : a+b+c=2) (hl:l≤a) (hm:m≤c) :
    b≤2-l-m := by omega
theorem le_triple_2 (a b c l m : ℤ) (hs : a+b+c=2) (hl:l≤a) (hm:m≤b) :
    c≤2-l-m := by omega
theorem ge_triple_0 (a b c l m : ℤ) (hs : a+b+c=2) (hl:b≤l) (hm:c≤m) :
    2-l-m≤a := by omega
theorem ge_triple_1 (a b c l m : ℤ) (hs : a+b+c=2) (hl:a≤l) (hm:c≤m) :
    2-l-m≤b := by omega
theorem ge_triple_2 (a b c l m : ℤ) (hs : a+b+c=2) (hl:a≤l) (hm:b≤m) :
    2-l-m≤c := by omega
theorem bounds_conflict (x l u : ℤ) (hl:l≤x) (hu:x≤u) (h:u<l) : False := by omega
theorem split01 (x : ℤ) (hl:0≤x) (hu:x≤1) : x=0∨x=1 := by omega
theorem split12 (x : ℤ) (hl:1≤x) (hu:x≤2) : x=1∨x=2 := by omega
theorem split02 (x : ℤ) (hl:0≤x) (hu:x≤2) : x=0∨x=1∨x=2 := by omega

end BinaryOnePR
