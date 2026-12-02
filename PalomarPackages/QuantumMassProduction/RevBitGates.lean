module
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Function.Basic
@[expose] public section
namespace RevBitGates
inductive Gate (W : Type)
  | x (t : W)
  | cx (c t : W)
  | ccx (a b t : W)
deriving DecidableEq

def Gate.cost : Gate W → Nat
  | .x _ => 0
  | .cx _ _ => 1
  | .ccx _ _ _ => 8

def Gate.eval [DecidableEq W] (g : Gate W) (s : W → Bool) : W → Bool :=
  match g with
  | .x t => Function.update s t (!s t)
  | .cx c t => Function.update s t (s t ^^ s c)
  | .ccx a b t => Function.update s t (s t ^^ (s a && s b))

def Gate.good : Gate W → Prop
  | .x _ => True
  | .cx c t => c ≠ t
  | .ccx a b t => a ≠ b ∧ a ≠ t ∧ b ≠ t

def run [DecidableEq W] (gs : List (Gate W)) (s : W → Bool) : W → Bool :=
  gs.foldl (fun s g => g.eval s) s

def cost (gs : List (Gate W)) : Nat := (gs.map Gate.cost).sum

@[simp] theorem run_nil [DecidableEq W] (s : W → Bool) : run [] s = s := rfl
@[simp] theorem run_cons [DecidableEq W] (g : Gate W) (gs : List (Gate W)) (s : W → Bool) :
    run (g :: gs) s = run gs (g.eval s) := rfl
theorem run_append [DecidableEq W] (gs hs : List (Gate W)) (s : W → Bool) :
    run (gs ++ hs) s = run hs (run gs s) := by simp [run,List.foldl_append]
@[simp] theorem cost_nil : cost ([] : List (Gate W)) = 0 := rfl
@[simp] theorem cost_cons (g : Gate W) (gs : List (Gate W)) : cost (g::gs) = g.cost + cost gs := rfl
@[simp] theorem cost_append (g h : List (Gate W)) : cost (g++h) = cost g + cost h := by simp [cost]
@[simp] theorem cost_reverse (g : List (Gate W)) : cost g.reverse = cost g := by simp [cost,List.map_reverse]

theorem Gate.involution [DecidableEq W] (g : Gate W) (h : g.good) (s : W → Bool) :
    g.eval (g.eval s) = s := by
  funext i
  cases g with
  | x t =>
    by_cases ht:i=t
    · subst i; simp [Gate.eval]
    · simp [Gate.eval,Function.update_of_ne ht]
  | cx c t =>
    have hc : c ≠ t := h
    by_cases ht:i=t
    · subst i; simp [Gate.eval,Function.update_of_ne hc]
    · simp [Gate.eval,Function.update_of_ne ht]
  | ccx a b t =>
    obtain ⟨_,ha,hb⟩ := h
    by_cases ht:i=t
    · subst i; simp [Gate.eval,Function.update_of_ne ha,Function.update_of_ne hb]
    · simp [Gate.eval,Function.update_of_ne ht]

theorem reverse_run [DecidableEq W] (gs : List (Gate W)) (hg : ∀ g ∈ gs, g.good)
    (s : W → Bool) : run gs.reverse (run gs s) = s := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons,run_append]
    simp only [run_cons,run_nil]
    rw [ih]
    · simpa using g.involution (hg g (by simp)) s
    · intro h hh; exact hg h (by simp [hh])

-- Comparator wires: a,b are keys, carry is scratch, flag is retained.
inductive Wire
  | a (i : Nat)
  | b (i : Nat)
  | carry (i : Nat)
  | flag
deriving DecidableEq

def stage (i : Nat) : List (Gate Wire) :=
  [.cx (.carry i) (.carry (i+1)),
   .ccx (.a i) (.carry i) (.carry (i+1)),
   .ccx (.b i) (.carry i) (.carry (i+1)),
   .x (.b i),
   .ccx (.a i) (.b i) (.carry (i+1)),
   .x (.b i)]

def evalCarry (a b c : Bool) : Bool := if a = b then c else a

theorem stage_cost (i : Nat) : cost (stage i) = 25 := rfl

theorem stage_good (i : Nat) : ∀ g ∈ stage i, g.good := by
  simp [stage,Gate.good]

theorem stage_eval (i : Nat) (s : Wire → Bool) :
    run (stage i) s = Function.update s (.carry (i+1))
      (s (.carry (i+1)) ^^ evalCarry (s (.a i)) (s (.b i)) (s (.carry i))) := by
  funext j
  cases j with
  | a j => simp [stage,Gate.eval]
  | b j =>
    by_cases h : j=i
    · subst j; simp [stage,Gate.eval]
    · simp [stage,Gate.eval,h]
  | carry j =>
    by_cases h : j=i+1
    · subst j
      simp [stage,Gate.eval,evalCarry]
      cases s (.carry (i+1)) <;> cases s (.a i) <;> cases s (.b i) <;> cases s (.carry i) <;> decide
    · simp [stage,Gate.eval,h]
  | flag => simp [stage,Gate.eval]

def stages : Nat → List (Gate Wire)
  | 0 => []
  | n+1 => stages n ++ stage n

theorem stages_good (n : Nat) : ∀ g ∈ stages n, g.good := by
  induction n with
  | zero => simp [stages]
  | succ n ih =>
    intro g hg
    simp only [stages,List.mem_append] at hg
    exact hg.elim (ih g) (stage_good n g)

@[simp] theorem stages_cost (n : Nat) : cost (stages n) = 25*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stages,cost_append,stage_cost,ih]; omega

def keyValue (a : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => keyValue a n + (if a n then 2^n else 0)

theorem keyValue_lt (a : Nat → Bool) (n : Nat) : keyValue a n < 2^n := by
  induction n with
  | zero => simp [keyValue]
  | succ n ih => rw [keyValue,Nat.pow_succ]; split <;> omega

theorem value_carry (a b : Nat → Bool) (n : Nat) :
    evalCarry (a n) (b n) (decide (keyValue b n < keyValue a n)) =
      decide (keyValue b (n+1) < keyValue a (n+1)) := by
  have ha := keyValue_lt a n
  have hb := keyValue_lt b n
  cases h1:a n <;> cases h2:b n <;> simp [evalCarry,keyValue,h1,h2]
  all_goals omega

def init (a b : Nat → Bool) (f : Bool) : Wire → Bool
  | .a i => a i
  | .b i => b i
  | .carry _ => false
  | .flag => f

def work (a b : Nat → Bool) (f : Bool) (n : Nat) : Wire → Bool
  | .a i => a i
  | .b i => b i
  | .carry i => if i ≤ n then decide (keyValue b i < keyValue a i) else false
  | .flag => f

theorem work_succ (a b : Nat → Bool) (f : Bool) (n : Nat) :
    run (stage n) (work a b f n) = work a b f (n+1) := by
  rw [stage_eval]
  funext w
  cases w with
  | a i => simp [work]
  | b i => simp [work]
  | flag => simp [work]
  | carry i =>
    by_cases h:i=n+1
    · subst i
      have hn : ¬n+1≤n := by omega
      simp [work,hn,value_carry]
    · have hle : i ≤ n+1 ↔ i ≤ n := by omega
      simp [work,h,hle]

theorem work_zero (a b : Nat → Bool) (f : Bool) : work a b f 0 = init a b f := by
  funext w
  cases w with
  | carry i =>
    by_cases h:i=0
    · subst i; simp [work,init,keyValue]
    · simp [work,init,h]
  | a i => rfl
  | b i => rfl
  | flag => rfl

theorem stages_eval (a b : Nat → Bool) (f : Bool) (n : Nat) :
    run (stages n) (init a b f) = work a b f n := by
  induction n with
  | zero => simp [stages,work_zero]
  | succ n ih => rw [stages,run_append,ih,work_succ]

def comparison (n : Nat) : List (Gate Wire) :=
  stages n ++ [.cx (.carry n) .flag] ++ (stages n).reverse

theorem comparison_cost (n : Nat) : cost (comparison n) = 50*n+1 := by
  simp [comparison,Gate.cost]; omega

theorem copy_flag (a b : Nat → Bool) (f : Bool) (n : Nat) :
    (Gate.cx (.carry n) .flag).eval (work a b f n) =
      work a b (f ^^ decide (keyValue b n < keyValue a n)) n := by
  funext w
  cases w <;> simp [Gate.eval,work]

theorem comparison_eval (a b : Nat → Bool) (f : Bool) (n : Nat) :
    run (comparison n) (init a b f) =
      init a b (f ^^ decide (keyValue b n < keyValue a n)) := by
  simp only [comparison,run_append,stages_eval,run_cons,run_nil,copy_flag]
  rw [← stages_eval]
  exact reverse_run _ (stages_good n) _

end RevBitGates
