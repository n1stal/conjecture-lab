module
public import CausalProof.WholePrograms

@[expose] public section
noncomputable section
namespace CommonMonodromy
open SameOrderBox
set_option allowUnsafeReducibility true in
attribute [local reducible] constantSizes
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- A local cursor retains only its private current input data and the
fixed remaining program. The remote data are not stored. -/
inductive CursorA (q:ℕ)(A B:Type):Type 1
  | mk {X Y:Type}(P:SyncProgram q A B X Y)(x:X)
inductive CursorB (q:ℕ)(A B:Type):Type 1
  | mk {X Y:Type}(P:SyncProgram q A B X Y)(y:Y)

/-- The joint cursor is used only in the analysis of the paired digits. -/
inductive JointCursor (q:ℕ)(A B:Type):Type 1
  | mk {X Y:Type}(P:SyncProgram q A B X Y)(x:X)(y:Y)

variable {q:ℕ}{A B:Type}

def askA : CursorA q A B → Bool
  | .mk (.stop _ _) _ => false
  | .mk (.next f _ _) x => f x

def askB : CursorB q A B → Bool
  | .mk (.stop _ _) _ => false
  | .mk (.next _ g _) y => g y

def outA : CursorA q A B → Option A
  | .mk (.stop f _) x => some (f x)
  | .mk (.next _ _ _) _ => none

def outB : CursorB q A B → Option B
  | .mk (.stop _ g) y => some (g y)
  | .mk (.next _ _ _) _ => none

def stepA : CursorA q A B → ZMod q → CursorA q A B
  | .mk (.stop f g) x,_ => .mk (.stop f g) x
  | .mk (.next _ _ R) x,z => .mk R (x,z)

def stepB : CursorB q A B → ZMod q → CursorB q A B
  | .mk (.stop f g) y,_ => .mk (.stop f g) y
  | .mk (.next _ _ R) y,z => .mk R (y,z)

def projectA : JointCursor q A B → CursorA q A B
  | .mk P x _ => .mk P x

def projectB : JointCursor q A B → CursorB q A B
  | .mk P _ y => .mk P y

def stepJoint : JointCursor q A B → ZMod q → JointCursor q A B
  | .mk (.stop f g) x y,_ => .mk (.stop f g) x y
  | .mk (.next f g R) x y,z =>
    .mk R (x,z) (y,z+bitProduct (f x) (g y) q)

def cursorLength : JointCursor q A B → ℕ
  | .mk P _ _ => P.length

def cursorEval : JointCursor q A B → (ℕ → ZMod q) → ℕ → A×B
  | .mk P x y,t,j => P.evaluate x y t j

lemma projectA_step (C:JointCursor q A B)(z:ZMod q):
    projectA (stepJoint C z)=stepA (projectA C) z := by
  cases C with
  | mk P x y => cases P <;> rfl

lemma projectB_step (C:JointCursor q A B)(z:ZMod q):
    projectB (stepJoint C z)=stepB (projectB C)
      (z+bitProduct (askA (projectA C)) (askB (projectB C)) q) := by
  cases C with
  | mk P x y => cases P <;> rfl

lemma stepA_stable (C:CursorA q A B)(z:ZMod q)(a:A)
    (h:outA C=some a):outA (stepA C z)=some a := by
  cases C with
  | mk P x =>
    cases P with
    | stop f g => exact h
    | next f g R => simp [outA] at h

lemma stepB_stable (C:CursorB q A B)(z:ZMod q)(b:B)
    (h:outB C=some b):outB (stepB C z)=some b := by
  cases C with
  | mk P y =>
    cases P with
    | stop f g => exact h
    | next f g R => simp [outB] at h

def advance {S:Type*}(step:S → ZMod q → S)(c:S):
    (n:ℕ) → History (constantSizes q) n → S
  | 0,_ => c
  | n+1,w => step (advance step c n w.1) w.2

lemma advanceA_stable (C:CursorA q A B){n m:ℕ}
    {u:History (constantSizes q) n}{v:History (constantSizes q) m}
    (h:Extends (constantSizes q) n m u v)(a:A)
    (ha:outA (advance stepA C n u)=some a):
    outA (advance stepA C m v)=some a := by
  induction h with
  | refl => exact ha
  | step h z ih => exact stepA_stable _ _ a (ih ha)

lemma advanceB_stable (C:CursorB q A B){n m:ℕ}
    {u:History (constantSizes q) n}{v:History (constantSizes q) m}
    (h:Extends (constantSizes q) n m u v)(b:B)
    (hb:outB (advance stepB C n u)=some b):
    outB (advance stepB C m v)=some b := by
  induction h with
  | refl => exact hb
  | step h z ih => exact stepB_stable _ _ b (ih hb)

/-- Each compiled local strategy reads only its own returned digits
and stops exactly when the fixed finite program stops. Extra dummy
digits are ignored after stopping, as in the original tape definition. -/
def compileA {X Y:Type}(P:SyncProgram q A B X Y):GLocal (constantSizes q) X A where
  input x n w:=askA (advance stepA (.mk P x) n w)
  output x n w:=outA (advance stepA (.mk P x) n w)
  stable x _ _ _ _ a h ha:=advanceA_stable (.mk P x) h a ha

def compileB {X Y:Type}(P:SyncProgram q A B X Y):GLocal (constantSizes q) Y B where
  input y n w:=askB (advance stepB (.mk P y) n w)
  output y n w:=outB (advance stepB (.mk P y) n w)
  stable y _ _ _ _ b h hb:=advanceB_stable (.mk P y) h b hb

/-- The compiled actual resource recursion is exactly the cursor
recursion on every finite history, for both private local cursors. -/
theorem compile_pair_proj {X Y:Type}(P:SyncProgram q A B X Y)(x:X)(y:Y)
    (n:ℕ)(w:History (constantSizes q) n):
    projectA (advance stepJoint (.mk P x y) n w)=
      advance stepA (.mk P x) n w ∧
    projectB (advance stepJoint (.mk P x y) n w)=
      advance stepB (.mk P y) n
        (run (constantSizes q)
          (gWire (constantSizes q) (compileA P).input (compileB P).input x y n) w) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rcases w with ⟨w,z⟩
    have h:=ih w
    constructor
    · change projectA (stepJoint (advance stepJoint (.mk P x y) n w) z)=_
      rw [projectA_step,h.1]
      rfl
    · simp only [advance,projectB_step,gWire,run]
      rw [h.1,h.2]
      rfl

lemma step_length (C:JointCursor q A B)(z:ZMod q):
    cursorLength (stepJoint C z)=cursorLength C-1 := by
  cases C with
  | mk P x y => cases P <;> simp [cursorLength,stepJoint,SyncProgram.length]

lemma advance_length {X Y:Type}(P:SyncProgram q A B X Y)(x:X)(y:Y)
    (n:ℕ)(w:History (constantSizes q) n):
    cursorLength (advance stepJoint (.mk P x y) n w)=P.length-n := by
  induction n with
  | zero => simp [advance,cursorLength]
  | succ n ih =>
    change cursorLength (stepJoint (advance stepJoint (.mk P x y) n w.1) w.2)=_
    rw [step_length,ih]
    omega

lemma cursor_done (C:JointCursor q A B)(h:cursorLength C=0):
    ∃ a b,outA (projectA C)=some a∧outB (projectB C)=some b∧
      ∀ t j,cursorEval C t j=(a,b) := by
  cases C with
  | mk P x y =>
    cases P with
    | stop f g => exact ⟨f x,g y,rfl,rfl,fun _ _ => rfl⟩
    | next f g R => simp [cursorLength,SyncProgram.length] at h

lemma cursor_pending (C:JointCursor q A B)(h:0<cursorLength C):
    outA (projectA C)=none∧outB (projectB C)=none := by
  cases C with
  | mk P x y =>
    cases P with
    | stop f g => simp [cursorLength,SyncProgram.length] at h
    | next f g R => exact ⟨rfl,rfl⟩

lemma cursorStep_eval [NeZero q](C:JointCursor q A B)(z:ZMod q)
    (t:ℕ → ZMod q)(j:ℕ):
    cursorEval (stepJoint C z) t (j+1)=
      cursorEval C (Function.update t j z) j := by
  cases C with
  | mk P x y =>
    cases P with
    | stop f g => rfl
    | next f g R =>
      simp only [stepJoint,cursorEval,SyncProgram.evaluate,Function.update_self]
      apply R.evaluate_congr
      intro k hk
      symm
      exact Function.update_of_ne (by omega) _ _

/-- Every actually consumed paired prefix preserves the exact
group-valued support relation of the physical finite program. -/
theorem advance_support [NeZero q]{G X Y:Type}[Group G]
    (P:SyncProgram q G G X Y)(f:X → Y → G)(hP:GroupSupport P f)
    (x:X)(y:Y)(n:ℕ)(w:History (constantSizes q) n)(t:ℕ → ZMod q):
    (cursorEval (advance stepJoint (.mk P x y) n w) t n).2=
      f x y*(cursorEval (advance stepJoint (.mk P x y) n w) t n).1 := by
  induction n generalizing t with
  | zero => exact hP x y t 0
  | succ n ih =>
    change (cursorEval (stepJoint (advance stepJoint (.mk P x y) n w.1) w.2) t (n+1)).2=
      f x y*(cursorEval (stepJoint (advance stepJoint (.mk P x y) n w.1) w.2) t (n+1)).1
    rw [cursorStep_eval]
    exact ih w.1 _

#print axioms compile_pair_proj
#print axioms advance_support
end CommonMonodromy
