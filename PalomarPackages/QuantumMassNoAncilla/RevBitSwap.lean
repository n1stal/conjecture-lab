module
public import RevBitGates
@[expose] public section
namespace RevBitGates

def Gate.rename (e : W → V) : Gate W → Gate V
  | .x t => .x (e t)
  | .cx c t => .cx (e c) (e t)
  | .ccx a b t => .ccx (e a) (e b) (e t)

@[simp] theorem Gate.rename_cost (e : W → V) (g : Gate W) :
    (g.rename e).cost = g.cost := by cases g <;> rfl

theorem Gate.rename_good {e : W → V} (he : Function.Injective e)
    (g : Gate W) (hg : g.good) : (g.rename e).good := by
  cases g <;> simp_all [Gate.rename,Gate.good,he.ne_iff]

theorem Gate.rename_eval [DecidableEq W] [DecidableEq V] {e : W → V}
    (he : Function.Injective e) (g : Gate W) (s : V → Bool) :
    (g.rename e).eval s ∘ e = g.eval (s ∘ e) := by
  funext j
  cases g <;> simp [Gate.rename,Gate.eval,Function.update,he.eq_iff]

theorem Gate.rename_untouched [DecidableEq V] (e : W → V) (g : Gate W)
    (s : V → Bool) (j : V) (hj : ∀ i, j ≠ e i) : (g.rename e).eval s j = s j := by
  cases g <;> simp [Gate.rename,Gate.eval,Function.update,hj]

@[simp] theorem rename_cost (e : W → V) (gs : List (Gate W)) :
    cost (gs.map (Gate.rename e)) = cost gs := by
  induction gs <;> simp_all

theorem rename_run [DecidableEq W] [DecidableEq V] {e : W → V}
    (he : Function.Injective e) (gs : List (Gate W)) (s : V → Bool) :
    run (gs.map (Gate.rename e)) s ∘ e = run gs (s ∘ e) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons,run_cons,ih,Gate.rename_eval he]

theorem rename_untouched [DecidableEq V] (e : W → V) (gs : List (Gate W))
    (s : V → Bool) (j : V) (hj : ∀ i, j ≠ e i) :
    run (gs.map (Gate.rename e)) s j = s j := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih => simpa only [List.map_cons,run_cons,ih] using g.rename_untouched e s j hj

theorem comparison_good (n : Nat) : ∀ g ∈ comparison n, g.good := by
  intro g hg
  simp only [comparison,List.mem_append,List.mem_singleton,List.mem_reverse] at hg
  rcases hg with (h|h)|h
  · exact stages_good n g h
  · subst g; simp [Gate.good]
  · exact stages_good n g h

theorem keyValue_testBit (x n : Nat) : keyValue x.testBit n = x % 2^n := by
  induction n with
  | zero => simp [keyValue,Nat.mod_one]
  | succ n ih =>
    rw [keyValue,ih,Nat.pow_succ,Nat.mod_mul,Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (x / 2^n) with h|h <;> simp [h]

theorem keyValue_testBit_of_lt {x n : Nat} (h : x < 2^n) :
    keyValue x.testBit n = x := by rw [keyValue_testBit,Nat.mod_eq_of_lt h]

def cswap (c a b : W) : List (Gate W) :=
  [.cx a b, .ccx c b a, .cx a b]

@[simp] theorem cswap_cost (c a b : W) : cost (cswap c a b) = 10 := rfl

theorem cswap_good (c a b : W) (ha : c ≠ a) (hb : c ≠ b) (hab : a ≠ b) :
    ∀ g ∈ cswap c a b, g.good := by
  simp [cswap,Gate.good,ha,hb,hab,Ne.symm hab]

theorem cswap_eval [DecidableEq W] (c a b : W) (_ha : c ≠ a) (hb : c ≠ b) (hab : a ≠ b)
    (s : W → Bool) :
    run (cswap c a b) s = if s c then Function.update (Function.update s a (s b)) b (s a) else s := by
  funext i
  rw [cswap]
  by_cases hai:i=a
  · subst i
    cases hc:s c <;> cases hs:s a <;> cases ht:s b <;> simp [Gate.eval,hb,hab,Ne.symm hab,hc,hs,ht]
  · by_cases hbi:i=b
    · subst i
      cases hc:s c <;> cases hs:s a <;> cases ht:s b <;> simp [Gate.eval,hb,hab,Ne.symm hab,hc,hs,ht]
    · cases s c <;> simp [Gate.eval,hai,hbi]

end RevBitGates
