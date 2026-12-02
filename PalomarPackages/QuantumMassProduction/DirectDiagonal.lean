module
public import QuantumCompile
public import QuantumPhase
public import BatchCompile
@[expose] public section
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace DirectDiagonal
noncomputable section
open QuantumGate
open scoped Classical

abbrev RG := RevBitGates.Gate
abbrev Rstate (W : Type) := W ⊕ Nat → Bool
abbrev data {W : Type} (s : Rstate W) (w : W) := s (.inl w)
abbrev carry {W : Type} (s : Rstate W) (i : Nat) := s (.inr i)

def andStage {W : Type} (w : W) (b : Bool) (i : Nat) : List (RG (W ⊕ Nat)) :=
  if b then [.ccx (.inl w) (.inr i) (.inr (i+1))]
  else [.x (.inl w), .ccx (.inl w) (.inr i) (.inr (i+1)), .x (.inl w)]

theorem andStage_eval {W : Type} [DecidableEq W] (w : W) (b : Bool) (i : Nat) (s : Rstate W) :
    RevBitGates.run (andStage w b i) s =
      Function.update s (.inr (i+1))
        (carry s (i+1) ^^ ((data s w == b) && carry s i)) := by
  funext j
  cases b <;> cases j with
  | inl v =>
    by_cases h:v=w <;> simp [andStage,RevBitGates.Gate.eval,h]
  | inr j =>
    by_cases h:j=i+1
    · subst j; simp [andStage,RevBitGates.Gate.eval]
    · simp [andStage,RevBitGates.Gate.eval,h]

theorem andStage_good {W : Type} (w : W) (b : Bool) (i : Nat) :
    ∀ g∈andStage w b i,g.good := by
  cases b <;> simp [andStage,RevBitGates.Gate.good]

theorem andStage_cost {W : Type} (w : W) (b : Bool) (i : Nat) :
    RevBitGates.cost (andStage w b i) = 8 := by cases b <;> rfl

def stages {W : Type} (y : W → Bool) (ws : List W) (i : Nat) : List (RG (W ⊕ Nat)) :=
  match ws with
  | [] => []
  | w::ws => andStage w (y w) i ++ stages y ws (i+1)

theorem stages_good {W : Type} (y : W→Bool) (ws : List W) (i : Nat) :
    ∀ g ∈ stages y ws i, g.good := by
  induction ws generalizing i with
  | nil => simp [stages]
  | cons w ws ih =>
    intro g hg
    simp only [stages,List.mem_append] at hg
    exact hg.elim (andStage_good w (y w) i g) (ih (i+1) g)

theorem stages_cost {W : Type} (y : W→Bool) (ws : List W) (i : Nat) :
    RevBitGates.cost (stages y ws i) = 8*ws.length := by
  induction ws generalizing i with
  | nil => rfl
  | cons w ws ih => simp [stages,andStage_cost,ih]; omega

theorem stages_last {W : Type} [DecidableEq W] (y : W→Bool) (ws : List W) (i : Nat)
    (s : Rstate W) (h : ∀ j, i<j → carry s j=false) :
    carry (RevBitGates.run (stages y ws i) s) (i+ws.length) =
      (carry s i && ws.all (fun w => data s w == y w)) := by
  induction ws generalizing i s with
  | nil => simp [stages]
  | cons w ws ih =>
    rw [stages,RevBitGates.run_append,andStage_eval]
    have hi : ∀ j, i+1<j → carry (Function.update s (.inr (i+1))
        (carry s (i+1) ^^ ((data s w == y w) && carry s i))) j=false := by
      intro j hj
      simp [Function.update,show j≠i+1 by omega,h j (by omega)]
    rw [show i+(w::ws).length=i+1+ws.length by simp; omega,ih _ _ hi]
    simp [Function.update,h (i+1) (by omega),Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

def flag {W : Type} (y : W→Bool) (ws : List W) : List (RG (W ⊕ Nat)) :=
  .x (.inr 0) :: stages y ws 0

theorem flag_good {W : Type} (y : W→Bool) (ws : List W) :
    ∀ g∈flag y ws,g.good := by
  intro g h
  simp only [flag,List.mem_cons] at h
  rcases h with rfl|h
  · trivial
  · exact stages_good y ws 0 g h

theorem flag_cost {W : Type} (y : W→Bool) (ws : List W) :
    RevBitGates.cost (flag y ws) = 8*ws.length := by
  simp [flag,RevBitGates.Gate.cost,stages_cost]

theorem flag_last {W : Type} [DecidableEq W] (y x : W→Bool) (ws : List W)
    (hws : ∀ w, w∈ws) :
    carry (RevBitGates.run (flag y ws) (joinZero (A:=Nat) x)) ws.length = decide (x=y) := by
  rw [flag,RevBitGates.run_cons]
  let s : Rstate W := (RevBitGates.Gate.x (.inr 0)).eval (joinZero (A:=Nat) x)
  have h : ∀ j:Nat, 0<j → carry s j=false := by
    intro j hj
    change (Function.update (joinZero (A:=Nat) x) (.inr 0) true) (.inr j) = false
    rw [Function.update_of_ne (by simp; omega)]
    rfl
  have h0 : carry s 0 = true := by
    change (Function.update (joinZero (A:=Nat) x) (.inr 0) true) (.inr 0) = true
    exact Function.update_self _ _ _
  have hd (w : W) : data s w = x w := by
    change (Function.update (joinZero (A:=Nat) x) (.inr 0) true) (.inl w) = x w
    rw [Function.update_of_ne (by simp)]
    rfl
  have hh := stages_last y ws 0 s h
  simp only [Nat.zero_add,h0,Bool.true_and,hd] at hh
  exact hh.trans (by
    by_cases he:x=y
    · subst y; simp
    · simp only [he,decide_false]
      have hh : ¬ws.all (fun w=> x w == y w) = true := by
        intro h;apply he
        funext w
        have := List.all_eq_true.mp h w (hws w)
        simpa using this
      cases h':ws.all (fun w=> x w == y w) <;> simp_all
  )

def perm {W : Type} [DecidableEq W] (gs : List (RG W)) (hg : ∀ g∈gs,g.good) :
    (W→Bool) ≃ (W→Bool) where
  toFun := RevBitGates.run gs
  invFun := RevBitGates.run gs.reverse
  left_inv := RevBitGates.reverse_run gs hg
  right_inv s := by simpa using RevBitGates.reverse_run gs.reverse (fun g h => hg g (List.mem_reverse.mp h)) s

def mark {W : Type} (ws : List W) (y : W→Bool) (z : ℂ) : List (Gate (W ⊕ Nat)) :=
    QuantumPrimitive.compile (flag y ws) ++ [.one (.inr ws.length) (phaseMat z)] ++
      QuantumPrimitive.compile (flag y ws).reverse

theorem mark_valid {W : Type} (ws : List W) (y : W→Bool) (z : ℂ) (h : Complex.normSq z=1) :
    ∀ g∈mark ws y z,g.valid := by
  intro g hg
  simp only [mark,List.mem_append,List.mem_singleton] at hg
  rcases hg with (hg|rfl)|hg
  · exact QuantumPrimitive.compile_valid _ (flag_good y ws) g hg
  · exact phaseMat_valid z h
  · exact QuantumPrimitive.compile_valid _ (fun q hq=>flag_good y ws q (List.mem_reverse.mp hq)) g hg

theorem mark_cost {W : Type} (ws : List W) (y : W→Bool) (z : ℂ) :
    QuantumGate.cost (mark ws y z) ≤ 16*ws.length := by
  have h1 := QuantumPrimitive.compile_cost (flag y ws)
  have h2 := QuantumPrimitive.compile_cost (flag y ws).reverse
  rw [RevBitGates.cost_reverse,flag_cost] at h2
  rw [flag_cost] at h1
  simp only [mark,QuantumGate.cost_append]
  have hz : QuantumGate.cost [Gate.one (.inr ws.length : W ⊕ Nat) (phaseMat z)]=0 := rfl
  omega

theorem mark_clean {W : Type} [DecidableEq W] (ws : List W) (hws : ∀ w,w∈ws) (y : W→Bool)
    (z : ℂ) : CleanImplements (mark ws y z)
      (fun p x=> (if x=y then z else 1)*p x) := by
  apply clean_phase_sandwich _ _ _
    (perm (flag y ws) (flag_good y ws))
    (fun x=> if carry x ws.length then z else 1)
  · intro p; funext x
    exact QuantumPrimitive.compile_eval _ (flag_good y ws) p x
  · intro p; funext x
    rw [QuantumPrimitive.compile_eval _ (fun q hq=>flag_good y ws q (List.mem_reverse.mp hq)),List.reverse_reverse]
    rfl
  · intro p
    exact phase_gate_eval _ _ _
  · intro x; change (if carry (RevBitGates.run (flag y ws) (joinZero x)) ws.length then z else 1) = _
    rw [flag_last y x ws hws]
    simp

theorem finite_mark {W : Type} [DecidableEq W] (ws : List W) (hws : ∀ w,w∈ws)
    (f : (W→Bool)→ℂ) (hf : ∀ x,Complex.normSq (f x)=1) (ys : Finset (W→Bool)) :
    ∃ gs : List (Gate (W⊕Nat)), (∀ g∈gs,g.valid) ∧
      QuantumGate.cost gs ≤ 16*ws.length*ys.card ∧
      CleanImplements gs (fun p x => (if x∈ys then f x else 1)*p x) := by
  classical
  induction ys using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp [QuantumGate.cost],by intro p; simp [eval]⟩
  | @insert y ys hy ih =>
    obtain ⟨gs,hgv,hgc,hgi⟩ := ih
    refine ⟨gs ++ mark ws y (f y),?_,?_,?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with h|h
      · exact hgv g h
      · exact mark_valid ws y (f y) (hf y) g h
    · rw [QuantumGate.cost_append,Finset.card_insert_of_notMem hy,Nat.mul_succ]
      exact Nat.add_le_add hgc (mark_cost ws y (f y))
    · intro p
      rw [eval_append,hgi,mark_clean ws hws y (f y)]
      congr 1
      funext x
      by_cases h:x=y
      · subst x; simp [hy]
      · by_cases hx:x∈ys <;> simp [h,hx]

theorem direct_diag {W : Type} [DecidableEq W] [Fintype W]
    (f : (W→Bool)→ℂ) (hf : ∀ x,Complex.normSq (f x)=1) :
    ∃ gs : List (Gate (W⊕Nat)), (∀ g∈gs,g.valid) ∧
      QuantumGate.cost gs ≤ 16*Fintype.card W*Fintype.card (W→Bool) ∧
      CleanImplements gs (fun p x => f x * p x) := by
  classical
  obtain ⟨gs,hv,hc,hi⟩ := finite_mark Finset.univ.toList
    (by intro w; simp) f hf Finset.univ
  exact ⟨gs,hv,by simpa using hc,by simpa using hi⟩

theorem direct_diagBound (r n : ℕ) :
    DiagonalBound r n (16*Fintype.card (Fin r × Fin n)*Fintype.card ((Fin r × Fin n)→Bool)) Nat := by
  intro f hf
  apply direct_diag
  intro x
  change Complex.normSq (∏ j : Fin r, f (StateFactor.row x j)) = 1
  have h (s : Finset (Fin r)) : Complex.normSq (∏ j∈s, f (StateFactor.row x j)) = 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih => rw [Finset.prod_insert hj,Complex.normSq_mul,hf,ih]; norm_num
  simpa using h Finset.univ


end
end DirectDiagonal
