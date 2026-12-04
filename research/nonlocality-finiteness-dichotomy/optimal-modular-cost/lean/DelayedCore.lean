module
public import AlternatingCycle
public import Mathlib.Data.List.Perm.Basic
@[expose] public section

namespace OptimalModPR
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- A raw transcript entry for a single labelled actual PR box. -/
structure Query where
  label : ℕ
  input : Bool
  output : Bool
  deriving DecidableEq

/-- The local rank machine. Waiting holds adjacent residual ranks,
one unread label and its value at the lower endpoint. A terminal
state remembers the zero-based accepted stage, absolute lifted rank,
and (if applicable) the sole label whose input was one. -/
inductive MachineState where
  | known (i : ℕ)
  | waiting (i t : ℕ) (lo : Bool)
  | done (stage absolute : ℕ) (flip : Option ℕ)
  deriving DecidableEq

/-- Literal finite local instruction tree. Each query chooses a resource
label and binary input before the returned bit is seen. -/
inductive Script where
  | finish (s : MachineState)
  | ask (label : ℕ) (input : Bool) (next : Bool → Script)

/-- Execute using the labelled uniform local output tape. The continuation
can read only its just-requested output. -/
def Script.execute (tape : ℕ → Bool) : Script → MachineState × List Query
  | .finish s => (s, [])
  | .ask j a k =>
    let z := tape j
    let r := (k z).execute tape
    (r.1, [⟨j,a,z⟩] ++ r.2)

def pick (i : ℕ) (lo z : Bool) : ℕ := if z = lo then i else i+1

def resolve (d n i t : ℕ) (lo : Bool) : Script :=
  let cut := residualCount d (n+1)
  if i+1 < cut then .finish (.waiting i t lo)
  else if cut ≤ i then
    .ask t true (fun z => .finish (.done n (pick i lo z) (some t)))
  else
    .ask t false (fun z =>
      let j := pick i lo z
      if j < cut then .finish (.known j)
      else .finish (.done n j none))

/-- Every transition is a literal local instruction tree. In the only
branch which delays a new bit, the state knows both endpoints in advance.
For an inherited pair the newly returned bit reverses orientation
exactly when it is one. -/
def machineStep (d : ℕ) (x : Bool) (n : ℕ) : MachineState → Script
  | .done k i f => .finish (.done k i f)
  | .known i =>
    let r := residualCount d n
    if i+1=r ∧ i%2=color x then resolve d n i n false
    else .ask n false (fun b =>
      let j := upIndex r i b
      if j < residualCount d (n+1) then .finish (.known j)
      else .finish (.done n j none))
  | .waiting i t lo =>
    .ask n false (fun b =>
      resolve d n (upEdge (residualCount d n) i b) t (if b then !lo else lo))

def machineRun (d : ℕ) (x : Bool) (tape : ℕ → Bool) :
    ℕ → MachineState × List Query
  | 0 => (.known 0, [])
  | n+1 =>
    let old := machineRun d x tape n
    let next := (machineStep d x n old.1).execute tape
    (next.1, old.2 ++ next.2)

/-- Independent labelled local fair-bit tapePrefix. -/
def tapePrefix (tape : ℕ → Bool) : ℕ → Word
  | 0 => []
  | n+1 => tapePrefix tape n ++ [tape n]

@[simp] theorem prefix_length (tape : ℕ → Bool) (n : ℕ) :
    (tapePrefix tape n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tapePrefix,ih]

theorem prefix_bit (tape : ℕ → Bool) {n j : ℕ} (hj : j < n) :
    bitAt (tapePrefix tape n) j=tape j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j<n
    · rw [tapePrefix,bit_snoc_old _ _ (by simpa using h),ih h]
    · have he : j=n := by omega
      subst j
      change bitAt (tapePrefix tape n++[tape n]) n=tape n
      simpa only [prefix_length] using bit_snoc_last (tapePrefix tape n) (tape n)

theorem prefix_take (tape : ℕ → Bool) {n m : ℕ} (h : n≤m) :
    (tapePrefix tape m).take n=tapePrefix tape n := by
  induction m with
  | zero =>
    have he:n=0:=by omega
    subst n; rfl
  | succ m ih =>
    by_cases he:n=m+1
    · subst n
      simpa only [prefix_length] using (List.take_length (l:=tapePrefix tape (m+1)))
    · have hn:n≤m:=by omega
      rw [tapePrefix,List.take_append_of_le_length (by simpa using hn)]
      exact ih hn

theorem word_eq_of_bits {u v : Word} (hlen : u.length=v.length)
    (h : ∀ j, j<u.length → bitAt u j=bitAt v j) : u=v := by
  apply List.ext_getElem hlen
  intro j hu hv
  have hh:=h j hu
  unfold bitAt at hh
  rw [List.getD_eq_getElem _ _ hu,List.getD_eq_getElem _ _ hv] at hh
  exact hh

theorem prefix_of_word {w : Word} {n : ℕ} (hn : w.length=n) :
    tapePrefix (bitAt w) n=w := by
  apply word_eq_of_bits (by simp [hn])
  intro j hj
  apply prefix_bit
  simpa using hj

theorem wordAt_injective {P : List Word} (hP : P.Nodup)
    {i j : ℕ} (hi : i<P.length) (hj : j<P.length)
    (h : wordAt P i=wordAt P j) : i=j := by
  unfold wordAt at h
  rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at h
  exact hP.getElem_inj.mp h

/-- A trace uses precisely the indicated tapePrefix labels, with at most
one intentionally delayed label. It records real query inputs and outputs,
not merely a cardinality. -/
def TraceOK (tape : ℕ → Bool) (n : ℕ)
    (missing flip : Option ℕ) (tr : List Query) : Prop :=
  (tr.map Query.label).Nodup ∧
  (∀ j, j ∈ tr.map Query.label ↔ j<n ∧ missing≠some j) ∧
  ∀ q∈tr,q.output=tape q.label ∧ q.input=decide (flip=some q.label)

theorem trace_zero (tape : ℕ → Bool) : TraceOK tape 0 none none [] := by
  simp [TraceOK]

theorem trace_length {tape : ℕ → Bool} {n : ℕ} {f : Option ℕ} {tr : List Query}
    (h : TraceOK tape n none f tr) : tr.length=n := by
  classical
  have he:(tr.map Query.label).toFinset=Finset.range n:=by
    ext j
    rw [List.mem_toFinset,Finset.mem_range,h.2.1]
    simp
  rw [←List.length_map (f:=Query.label),←List.toFinset_card_of_nodup h.1,he,Finset.card_range]

theorem trace_fresh {tape : ℕ → Bool} {n : ℕ} {missing : Option ℕ}
    {tr : List Query} (h : TraceOK tape n missing none tr) (hm : missing≠some n) :
    TraceOK tape (n+1) missing none (tr++[⟨n,false,tape n⟩]) := by
  have hn:n∉tr.map Query.label:=fun hh=>Nat.lt_irrefl _ ((h.2.1 n).mp hh).1
  refine ⟨?_,?_,?_⟩
  · simp only [List.map_append,List.map_cons,List.map_nil,List.nodup_append']
    refine ⟨h.1,by simp,?_⟩
    intro j hj hj'
    have he:j=n:=by simpa using hj'
    exact hn (he▸hj)
  · intro j
    simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton,h.2.1]
    constructor
    · rintro (⟨hj,hmj⟩|rfl)
      · exact ⟨by omega,hmj⟩
      · exact ⟨by omega,hm⟩
    · rintro ⟨hj,hmj⟩
      by_cases he:j=n
      · exact Or.inr he
      · exact Or.inl ⟨by omega,hmj⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact h.2.2 q hq
    · have he:q=⟨n,false,tape n⟩:=by simpa using hq
      subst q
      simp

/-- At the new join the fresh label has not yet been queried. -/
theorem trace_delay {tape : ℕ → Bool} {n : ℕ} {tr : List Query}
    (h : TraceOK tape n none none tr) :
    TraceOK tape (n+1) (some n) none tr := by
  refine ⟨h.1,?_,h.2.2⟩
  intro j
  rw [h.2.1]
  simp
  omega

/-- Resolving a delayed bit queries it once; all previous inputs were zero. -/
theorem trace_fill {tape : ℕ → Bool} {n t : ℕ} {tr : List Query}
    (ht:t<n) (h:TraceOK tape n (some t) none tr) (a:Bool) :
    TraceOK tape n none (if a then some t else none) (tr++[⟨t,a,tape t⟩]) := by
  have hn:t∉tr.map Query.label:=by
    rw [h.2.1]
    simp
  refine ⟨?_,?_,?_⟩
  · simp only [List.map_append,List.map_cons,List.map_nil,List.nodup_append']
    refine ⟨h.1,by simp,?_⟩
    intro j hj hj'
    have he:j=t:=by simpa using hj'
    exact hn (he▸hj)
  · intro j
    simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton,h.2.1]
    simp
    constructor
    · rintro (⟨hj,_⟩|rfl)
      · exact hj
      · exact ht
    · intro hj
      by_cases he:j=t
      · exact Or.inr he
      · exact Or.inl ⟨hj,Ne.symm he⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · have hq' := h.2.2 q hq
      have hne:q.label≠t:=by
        intro he
        apply hn
        rw [←he]
        exact List.mem_map.mpr ⟨q,hq,rfl⟩
      rcases hq' with ⟨hout,hin⟩
      refine ⟨hout,?_⟩
      rw [hin]
      cases a <;> simp [hne,Ne.symm hne]
    · have he:q=⟨t,a,tape t⟩:=by simpa using hq
      subst q
      cases a <;> simp

/-- Every individual local instruction is an actual causal bit query;
two tapes agreeing on all queried labels yield exactly the same record. -/
theorem Script.execute_congr (S:Script)(tape tape':ℕ→Bool)
    (h:∀ q∈(S.execute tape).2,tape' q.label=tape q.label) :
    S.execute tape'=S.execute tape := by
  induction S with
  | finish _ => rfl
  | ask j a k ih =>
    have he:tape' j=tape j:=h ⟨j,a,tape j⟩ (by simp [Script.execute])
    simp only [Script.execute,he]
    have hh:=ih (tape j) (by
      intro q hq
      apply h q
      simp [Script.execute,hq])
    rw [hh]

theorem machineRun_congr (d:ℕ)(x:Bool)(tape tape':ℕ→Bool)(n:ℕ)
    (h:∀ q∈(machineRun d x tape n).2,tape' q.label=tape q.label) :
    machineRun d x tape' n=machineRun d x tape n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp:=ih (by
      intro q hq
      apply h q
      simp [machineRun,hq])
    simp only [machineRun,hp]
    rw [Script.execute_congr _ _ _ (by
      intro q hq
      apply h q
      simp [machineRun,hq])]

#print axioms prefix_of_word
#print axioms trace_length
#print axioms trace_fill
#print axioms machineRun_congr
end OptimalModPR
