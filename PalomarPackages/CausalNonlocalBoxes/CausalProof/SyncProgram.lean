module
public import CausalProof.MonodromyTape
public import CausalProof.BoxCarry

@[expose] public section
noncomputable section
namespace CommonMonodromy
open SameOrderBox
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

/-- A literal finite common-order local program. Each next node
requests one fresh q-box, with both inputs functions only of the
current local data; each side adds its own returned digit to that
data. The tail therefore has exactly the larger local input types. -/
inductive SyncProgram (q:ℕ)(A B:Type):Type → Type → Type 1
  | stop {X Y:Type}(f:X → A)(g:Y → B):SyncProgram q A B X Y
  | next {X Y:Type}(f:X → Bool)(g:Y → Bool)
      (tail:SyncProgram q A B (X×ZMod q) (Y×ZMod q)):SyncProgram q A B X Y

namespace SyncProgram
variable {q:ℕ}{A B X Y:Type}

def length : {X Y:Type} → SyncProgram q A B X Y → ℕ
  | _,_,.stop _ _ => 0
  | _,_,.next _ _ P => P.length+1

/-- Actual coupling of independent labelled Alice digits, with Bob's
digit the true modular translate by the two local inputs. -/
def evaluate : {X Y:Type} → SyncProgram q A B X Y → X → Y → (ℕ → ZMod q) → ℕ → A×B
  | _,_,.stop f g,x,y,_,_ => (f x,g y)
  | _,_,.next f g P,x,y,tape,j => 
    let a:=tape j
    let b:=a+bitProduct (f x) (g y) q
    P.evaluate (x,a) (y,b) tape (j+1)

/-- Local reprocessing of the external data, no resource use. -/
def precomp : {X Y X' Y':Type} → SyncProgram q A B X Y →
    (X' → X) → (Y' → Y) → SyncProgram q A B X' Y'
  | _,_,_,_,.stop u v,f,g => .stop (u∘f) (v∘g)
  | _,_,_,_,.next u v Q,f,g => .next (u∘f) (v∘g)
    (precomp Q (fun p => (f p.1,p.2)) (fun p => (g p.1,p.2)))

/-- Local final output transformation, allowed to depend on one's
own external input and output (never remote data). -/
def postcomp {C D:Type} : {X Y:Type} → SyncProgram q A B X Y →
    (X → A → C) → (Y → B → D) → SyncProgram q C D X Y
  | _,_,.stop u v,f,g => .stop (fun x => f x (u x)) (fun y => g y (v y))
  | _,_,.next u v Q,f,g => .next u v
    (postcomp Q (fun p => f p.1) (fun p => g p.1))

/-- Concatenate two fixed finite programs in the same physical resource
order. The second may use each party's original local input and the
locally returned data from the first program. -/
def seq {C D:Type} : {X Y:Type} → SyncProgram q A B X Y →
    SyncProgram q C D (X×A) (Y×B) → SyncProgram q C D X Y
  | _,_,.stop f g,Q => Q.precomp (fun x => (x,f x)) (fun y => (y,g y))
  | _,_,.next f g R,Q => .next f g
    (seq R (Q.precomp (fun p => (p.1.1,p.2)) (fun p => (p.1.1,p.2))))

theorem length_precomp {X' Y':Type}(P:SyncProgram q A B X Y)(f:X' → X)(g:Y' → Y):
    (P.precomp f g).length=P.length := by
  induction P generalizing X' Y' with
  | stop => rfl
  | next u v R ih => simp [precomp,length,ih]

theorem evaluate_precomp {X' Y':Type}(P:SyncProgram q A B X Y)
    (f:X' → X)(g:Y' → Y)(x:X')(y:Y')(tape:ℕ → ZMod q)(j:ℕ):
    (P.precomp f g).evaluate x y tape j=P.evaluate (f x) (g y) tape j := by
  induction P generalizing X' Y' x y j with
  | stop => rfl
  | next u v R ih => simp [precomp,evaluate,ih]

theorem length_postcomp {C D:Type}(P:SyncProgram q A B X Y)(f:X → A → C)(g:Y → B → D):
    (P.postcomp f g).length=P.length := by
  induction P with
  | stop => rfl
  | next u v R ih => simp [postcomp,length,ih]

theorem evaluate_postcomp {C D:Type}(P:SyncProgram q A B X Y)
    (f:X → A → C)(g:Y → B → D)(x:X)(y:Y)(tape:ℕ → ZMod q)(j:ℕ):
    (P.postcomp f g).evaluate x y tape j=
      (f x (P.evaluate x y tape j).1,g y (P.evaluate x y tape j).2) := by
  induction P generalizing j with
  | stop => rfl
  | next u v R ih => simp [postcomp,evaluate,ih]

theorem length_seq {C D:Type}(P:SyncProgram q A B X Y)
    (Q:SyncProgram q C D (X×A) (Y×B)):
    (P.seq Q).length=P.length+Q.length := by
  induction P with
  | stop => simp [seq,length,length_precomp]
  | next u v R ih => simp [seq,length,ih,length_precomp];omega

theorem evaluate_seq {C D:Type}(P:SyncProgram q A B X Y)
    (Q:SyncProgram q C D (X×A) (Y×B))(x:X)(y:Y)(tape:ℕ → ZMod q)(j:ℕ):
    (P.seq Q).evaluate x y tape j=
      Q.evaluate (x,(P.evaluate x y tape j).1)
        (y,(P.evaluate x y tape j).2) tape (j+P.length) := by
  induction P generalizing j with
  | stop => simp [seq,length,evaluate,evaluate_precomp]
  | next u v R ih => 
    simp [seq,evaluate,ih,evaluate_precomp,length,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Finite same-order program for a primitive q-box. -/
def primitive (q:ℕ):SyncProgram q (ZMod q) (ZMod q) Bool Bool :=
  .next id id (.stop Prod.snd Prod.snd)

theorem primitive_relation (x y:Bool)(tape:ℕ → ZMod q)(j:ℕ):
    (primitive q).evaluate x y tape j=(tape j,tape j+bitProduct x y q) := rfl

end SyncProgram

/-- The same actual finite history-wiring functions can be compiled
into a fixed common-order local program. An intermediate node carries
literal previously returned resource history on each side. -/
def GOutputs (q:ℕ)(X A:Type):=X → (m:ℕ) → History (constantSizes q) m → A

def readSteps {q:ℕ}{X Y A B:Type}(f:GInputs (constantSizes q) X)
    (g:GInputs (constantSizes q) Y)(oA:GOutputs q X A)(oB:GOutputs q Y B):
    (k m:ℕ) → SyncProgram q A B
      (X×History (constantSizes q) m) (Y×History (constantSizes q) m)
  | 0,m => .stop (fun p => oA p.1 m p.2) (fun p => oB p.1 m p.2)
  | k+1,m => .next (fun p => f p.1 m p.2) (fun p => g p.1 m p.2)
    ((readSteps f g oA oB k (m+1)).precomp
      (fun p => (p.1.1,(p.1.2,p.2))) (fun p => (p.1.1,(p.1.2,p.2))))

/-- The finite block's run is the literal paired common-order history of
the original wire recursion, with no reinterpretation of local inputs. -/
theorem readSteps_actual {q:ℕ}{X Y A B:Type}(f:GInputs (constantSizes q) X)
    (g:GInputs (constantSizes q) Y)(oA:GOutputs q X A)(oB:GOutputs q Y B)
    (k m:ℕ)(x:X)(y:Y)(a:History (constantSizes q) m)
    (tape:ℕ → ZMod q)(j:ℕ):
    ∃ l:ℕ,l=m+k∧∃ w:History (constantSizes q) l,
      (readSteps f g oA oB k m).evaluate (x,a)
          (y,run (constantSizes q) (gWire (constantSizes q) f g x y m) a) tape j
      =(oA x l w,oB y l
        (run (constantSizes q) (gWire (constantSizes q) f g x y l) w)) := by
  induction k generalizing m a j with
  | zero => exact ⟨m,by simp,a,rfl⟩
  | succ k ih => 
    simp only [readSteps,SyncProgram.evaluate,SyncProgram.evaluate_precomp]
    obtain ⟨l,hl,w,hw⟩:=ih (m+1) (a,tape j) (j+1)
    refine ⟨l,by omega,w,?_⟩
    exact hw

theorem capacity_const (q:ℕ)(n:ℕ):
    capacity (constantSizes q) n=q^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [capacity_succ,ih,pow_succ];rfl

def extendOutput {q e n:ℕ}(f:Bool → History (constantSizes q) n → ZMod e):
    GOutputs q Bool (ZMod e):=
  fun x m a => if h:m=n then f x (cast (congrArg (History (constantSizes q)) h) a) else 0

def compileFinite {q e n:ℕ}(P:FiniteProtocol (constantSizes q) e n):
    SyncProgram q (ZMod e) (ZMod e) Bool Bool :=
  (readSteps P.inputA P.inputB (extendOutput P.outputA) (extendOutput P.outputB) n 0).precomp
    (fun x => (x,())) (fun y => (y,()))

theorem gWire_bool (q:ℕ)(f g:Inputs (constantSizes q))(x y:Bool)(n:ℕ):
    gWire (constantSizes q) f g x y n=wire (constantSizes q) f g x y n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [gWire,wire,ih]

theorem compileFinite_support {q e n:ℕ}(P:FiniteProtocol (constantSizes q) e n)
    (hP:finiteSupport P)(x y:Bool)(tape:ℕ → ZMod q)(j:ℕ):
    ((compileFinite P).evaluate x y tape j).2=
      ((compileFinite P).evaluate x y tape j).1+bitProduct x y e := by
  have h:=readSteps_actual P.inputA P.inputB (extendOutput P.outputA)
    (extendOutput P.outputB) n 0 x y () tape j
  obtain ⟨l,hl,w,hw⟩:=h
  have he:l=n:=by omega
  clear hl
  subst l
  have hh:((compileFinite P).evaluate x y tape j)=
      (P.outputA x w,P.outputB y ((finiteMap P x y).apply n w)):=by
    simpa [compileFinite,SyncProgram.evaluate_precomp,extendOutput,gWire_bool,
      finiteMap,wiring,PrefixShift.apply] using hw
  rw [hh]
  exact hP x y w

/-- Every cyclic q-power output alphabet can be exactly realized
with a finite common-order program by the prior radix carry. -/
def powerBox (q k:ℕ)[NeZero q]:SyncProgram q (ZMod (q^k)) (ZMod (q^k)) Bool Bool :=
  compileFinite (carryProtocol (constantSizes q) (q^k) k)

theorem powerBox_support (q k:ℕ)[NeZero q](hq:2 ≤ q)(x y:Bool)
    (tape:ℕ → ZMod q)(j:ℕ):
    ((powerBox q k).evaluate x y tape j).2=
      ((powerBox q k).evaluate x y tape j).1+bitProduct x y (q^k) := by
  apply compileFinite_support
  apply carry_support_of_dvd
  · intro i;exact hq
  · rw [capacity_const]

#print axioms SyncProgram.evaluate_seq
#print axioms readSteps_actual
#print axioms powerBox_support
end CommonMonodromy
