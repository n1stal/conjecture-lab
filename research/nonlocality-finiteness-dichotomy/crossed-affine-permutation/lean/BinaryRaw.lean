module
public import ResourceTree
public import DelayedCore

@[expose] public section
noncomputable section
namespace FixedPermutation
open FiniteQuantumNoUnit OptimalModPR
open scoped BigOperators
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual deterministic local decision trees, with a finite set of
independently supplied binary PR labels and unrestricted local adaptive
query orders. Adapted from the exact paired reconstruction lemma of
the common/crossed modular protocol companion, specialized to Boolean
digits and generalized to arbitrary output alphabet. -/
abbrev BTree (C:Type) := LocalTree ℕ Bool Bool C
abbrev Tape := ℕ → Bool

def WF {C:Type}(R:Finset ℕ):BTree C → Prop
  | .leaf _  =>  True
  | .query r _ k  =>  r∈R ∧ ∀ b:Bool,WF (R.erase r) (k b)

def inputs {C:Type}(t:BTree C)(a:Tape):Tape  := 
  match t with
  | .leaf _  =>  fun _ => false
  | .query r x k  =>  Function.update (inputs (k (a r)) a) r x

def output {C:Type}(t:BTree C)(a:Tape):C  := 
  match t with
  | .leaf o  =>  o
  | .query r _ k  =>  output (k (a r)) a

def trace {C:Type}(t:BTree C)(a:Tape):List Query  := 
  match t with
  | .leaf _ => []
  | .query r x k  =>  ⟨r,x,a r⟩::trace (k (a r)) a

lemma inputs_outside {C:Type}(t:BTree C)(R:Finset ℕ)(ht:WF R t)
    (a:Tape)(i:ℕ)(hi:i∉R):inputs t a i=false  :=  by
  induction t generalizing R with
  | leaf o  =>  rfl
  | query r x k ih  => 
    rcases ht with ⟨hr,hc⟩
    have hir:i≠r := by rintro rfl;exact hi hr
    rw [inputs,Function.update_of_ne hir]
    exact ih (a r) (R.erase r) (hc _) (fun hm => hi (Finset.mem_of_mem_erase hm))

lemma inputs_congr {C:Type}(t:BTree C)(R:Finset ℕ)(ht:WF R t)
    (a b:Tape)(hab:∀ i∈R,a i=b i):inputs t a=inputs t b  :=  by
  induction t generalizing R with
  | leaf o  =>  rfl
  | query r x k ih  => 
    rcases ht with ⟨hr,hc⟩
    simp only [inputs,hab r hr]
    rw [ih (b r) (R.erase r) (hc _) (fun i hi => hab i (Finset.mem_of_mem_erase hi))]

lemma output_congr {C:Type}(t:BTree C)(R:Finset ℕ)(ht:WF R t)
    (a b:Tape)(hab:∀ i∈R,a i=b i):output t a=output t b  :=  by
  induction t generalizing R with
  | leaf o  =>  rfl
  | query r x k ih  => 
    rcases ht with ⟨hr,hc⟩
    simp only [output,hab r hr]
    exact ih (b r) (R.erase r) (hc _) (fun i hi => hab i (Finset.mem_of_mem_erase hi))

def shifted (a r x:Bool):Bool := Bool.xor a (r&&x)

def translate {C:Type}(t:BTree C)(base remote:Tape):Tape  := 
  match t with
  | .leaf _  =>  base
  | .query r x k  => 
    let z := shifted (base r) (remote r) x
    Function.update (translate (k z) base remote) r z

lemma shifted_false (a r:Bool):shifted a r false=a := by simp [shifted]
lemma shifted_cancel (a r x:Bool):shifted (shifted a r x) x r=a := by
  cases a <;> cases r <;> cases x <;> decide

lemma translate_relation {C:Type}(t:BTree C)(R:Finset ℕ)(ht:WF R t)(base remote:Tape):
    ∀ i,translate t base remote i=shifted (base i) (remote i)
      (inputs t (translate t base remote) i)  :=  by
  induction t generalizing R with
  | leaf o  => 
    intro i
    simp only [translate,inputs,shifted_false]
  | query r x k ih  => 
    rcases ht with ⟨hr,hc⟩
    let z := shifted (base r) (remote r) x
    let tail := translate (k z) base remote
    let u := Function.update tail r z
    have hur:u r=z := Function.update_self _ _ _
    have ha:∀ i∈R.erase r,u i=tail i := by
      intro i hi
      exact Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
    have hv := inputs_congr (k z) (R.erase r) (hc z) u tail ha
    intro i
    change u i=shifted (base i) (remote i)
      (Function.update (inputs (k (u r)) u) r x i)
    rw [hur]
    by_cases hi:i=r
    · subst i
      rw [hur,Function.update_self]
    · rw [Function.update_of_ne hi,hv]
      change Function.update tail r z i=_
      rw [Function.update_of_ne hi]
      exact ih z (R.erase r) (hc z) i

lemma translate_unique {C:Type}(t:BTree C)(R:Finset ℕ)(ht:WF R t)
    (base remote v:Tape)
    (hv:∀ i,v i=shifted (base i) (remote i) (inputs t v i)):
    v=translate t base remote  :=  by
  induction t generalizing R v with
  | leaf o  => 
    funext i
    simpa only [inputs,shifted_false,translate] using hv i
  | query r x k ih  => 
    rcases ht with ⟨hr,hc⟩
    let z := shifted (base r) (remote r) x
    have hvr:v r=z := by simpa only [inputs,Function.update_self,z] using hv r
    let w := Function.update v r (base r)
    have hwv:∀ i∈R.erase r,w i=v i := by
      intro i hi
      exact Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
    have hvec := inputs_congr (k z) (R.erase r) (hc z) w v hwv
    have hw:∀ i,w i=shifted (base i) (remote i) (inputs (k z) w i) := by
      intro i
      by_cases hi:i=r
      · subst i
        have ho := inputs_outside (k z) (R.erase r) (hc z) w r (by simp)
        rw [ho,shifted_false]
        exact Function.update_self _ _ _
      · have hvi := hv i
        change v i=shifted (base i) (remote i)
          (Function.update (inputs (k (v r)) v) r x i) at hvi
        rw [hvr,Function.update_of_ne hi] at hvi
        rw [hvec]
        change Function.update v r (base r) i=_
        rw [Function.update_of_ne hi]
        exact hvi
    have ht' := ih z (R.erase r) (hc z) w hw
    funext i
    change v i=Function.update (translate (k z) base remote) r z i
    rw [←ht']
    by_cases hi:i=r
    · subst i
      simpa only [Function.update_self] using hvr
    · rw [Function.update_of_ne hi]
      exact (Function.update_of_ne hi _ _).symm

structure RawProtocol (n:ℕ)(C:Type) where
  alice:Bool → BTree C
  bob:Bool → BTree C
  alice_wf:∀ x,WF (Finset.range n) (alice x)
  bob_wf:∀ y,WF (Finset.range n) (bob y)

variable {n:ℕ}{C:Type}

def forwardRaw (P:RawProtocol n C)(x y:Bool)(a:Tape):Tape := 
  translate (P.bob y) a (inputs (P.alice x) a)

def backwardRaw (P:RawProtocol n C)(x y:Bool)(b:Tape):Tape := 
  translate (P.alice x) b (inputs (P.bob y) b)

lemma forwardRaw_relation (P:RawProtocol n C)(x y:Bool)(a:Tape)(i:ℕ):
    forwardRaw P x y a i=shifted (a i) (inputs (P.alice x) a i)
      (inputs (P.bob y) (forwardRaw P x y a) i) := 
  translate_relation _ _ (P.bob_wf y) _ _ i

lemma backwardRaw_relation (P:RawProtocol n C)(x y:Bool)(b:Tape)(i:ℕ):
    backwardRaw P x y b i=shifted (b i) (inputs (P.bob y) b i)
      (inputs (P.alice x) (backwardRaw P x y b) i) := 
  translate_relation _ _ (P.alice_wf x) _ _ i

lemma backward_forward_raw (P:RawProtocol n C)(x y:Bool)(a:Tape):
    backwardRaw P x y (forwardRaw P x y a)=a := by
  symm
  apply translate_unique (P.alice x) _ (P.alice_wf x)
  intro i
  change a i=shifted (forwardRaw P x y a i)
    (inputs (P.bob y) (forwardRaw P x y a) i) (inputs (P.alice x) a i)
  rw [forwardRaw_relation,shifted_cancel]

lemma forward_backward_raw (P:RawProtocol n C)(x y:Bool)(b:Tape):
    forwardRaw P x y (backwardRaw P x y b)=b := by
  symm
  apply translate_unique (P.bob y) _ (P.bob_wf y)
  intro i
  change b i=shifted (backwardRaw P x y b i)
    (inputs (P.alice x) (backwardRaw P x y b) i) (inputs (P.bob y) b i)
  rw [backwardRaw_relation,shifted_cancel]

def extend (a:Fin n → Bool):Tape := fun i => if h:i < n then a ⟨i,h⟩ else false
def restrict (a:Tape):Fin n → Bool := fun i => a i.val

lemma restrict_extend (a:Fin n → Bool):restrict (extend a)=a := by
  funext i
  simp [restrict,extend,i.isLt]

lemma extend_restrict (a:Tape)(h:∀ i,n ≤ i → a i=false):
    extend (restrict (n := n) a)=a := by
  funext i
  by_cases hi:i < n
  · simp [extend,restrict,hi]
  · simp [extend,hi,h i (by omega)]

lemma forward_outside (P:RawProtocol n C)(x y:Bool)(a:Fin n → Bool):
    ∀ i,n ≤ i → forwardRaw P x y (extend a) i=false := by
  intro i hi
  rw [forwardRaw_relation,inputs_outside _ _ (P.bob_wf y) _ _ (by simpa using Nat.not_lt.mpr hi),
    shifted_false]
  simp [extend,Nat.not_lt.mpr hi]

lemma backward_outside (P:RawProtocol n C)(x y:Bool)(a:Fin n → Bool):
    ∀ i,n ≤ i → backwardRaw P x y (extend a) i=false := by
  intro i hi
  rw [backwardRaw_relation,inputs_outside _ _ (P.alice_wf x) _ _ (by simpa using Nat.not_lt.mpr hi),
    shifted_false]
  simp [extend,Nat.not_lt.mpr hi]

/-- Exactly one paired complete Bob tape for every complete Alice
tape, with inverse. The uniform 2^n labelled values are the actual
independent-resource product law (dummy pads have no effect). -/
def rawPair (P:RawProtocol n C)(x y:Bool):(Fin n → Bool)≃(Fin n → Bool) where
  toFun a := restrict (forwardRaw P x y (extend a))
  invFun b := restrict (backwardRaw P x y (extend b))
  left_inv a := by
    dsimp only
    rw [extend_restrict _ (forward_outside P x y a),backward_forward_raw,restrict_extend]
  right_inv b := by
    dsimp only
    rw [extend_restrict _ (backward_outside P x y b),forward_backward_raw,restrict_extend]

def rawA (P:RawProtocol n C)(x:Bool)(a:Fin n → Bool):C := output (P.alice x) (extend a)
def rawB (P:RawProtocol n C)(y:Bool)(b:Fin n → Bool):C := output (P.bob y) (extend b)

def rawCell [DecidableEq C](P:RawProtocol n C)(x y:Bool)(a b:C):ℝ := 
  (∑ t:Fin n → Bool,if rawA P x t=a∧rawB P y (rawPair P x y t)=b then (1:ℝ) else 0)/(2:ℝ)^n

#print axioms rawPair
end FixedPermutation
