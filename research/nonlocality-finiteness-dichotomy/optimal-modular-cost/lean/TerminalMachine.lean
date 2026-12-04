module
public import DelayedInvariant
@[expose] public section

namespace OptimalModPR
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

lemma resAt_mem {d n i:ℕ}(hd:2 ≤ d)(hi:i < residualCount d n):
    resAt d n i∈residual d n :=
  wordAt_mem (by rwa [residual_length hd])

lemma done_prefix_accepted {d:ℕ}{x:Bool}{tape:ℕ→Bool}{n k i:ℕ}
    {f:Option ℕ}{tr:List Query}(hd:2 ≤ d)(h:DoneGood d x tape n k i f tr):
    tapePrefix tape (k+1)∈accepted d (k+1) := by
  obtain ⟨hj,hw⟩:=acceptedAt_succ hd h.2.1 h.2.2.1
  rw [h.2.2.2.1,←hw]
  exact wordAt_mem hj

/-- If the chronological tape reaches an accepted word, the actual
delayed query algorithm halts at that very depth, not at a later
or earlier stage. Its absolute rank is the indicated accepted index. -/
theorem terminal_from_accept {d:ℕ}(hd:2 ≤ d)(x:Bool)(tape:ℕ→Bool)
    (n i:ℕ)(hi:i < (accepted d (n+1)).length)
    (hp:tapePrefix tape (n+1)=wordAt (accepted d (n+1)) i):
    ∃ f:Option ℕ,
      (machineRun d x tape (n+1)).1=.done n (residualCount d (n+1)+i) f ∧
      DoneGood d x tape (n+1) n (residualCount d (n+1)+i) f
        (machineRun d x tape (n+1)).2 := by
  have h:=machineRun_good hd x tape (n+1)
  have hw:tapePrefix tape (n+1)∈accepted d (n+1):=hp.symm ▸ wordAt_mem hi
  cases he:(machineRun d x tape (n+1)).1 with
  | known j =>
    rw [he] at h
    change KnownGood d x tape (n+1) j _ at h
    have hr:tapePrefix tape (n+1)∈residual d (n+1):=h.2.1.symm ▸ resAt_mem hd h.1
    exact False.elim ((residual_accepted_disjoint d (n+1)) hr hw)
  | waiting j t lo =>
    rw [he] at h
    change WaitingGood d x tape (n+1) j t lo _ at h
    have hr:tapePrefix tape (n+1)∈residual d (n+1):=by
      rcases h.2.2.2.2.1 with hh|hh
      · rw [hh]; exact resAt_mem hd (by have:=h.1; omega)
      · rw [hh]; exact resAt_mem hd h.1
    exact False.elim ((residual_accepted_disjoint d (n+1)) hr hw)
  | done k j f =>
    rw [he] at h
    change DoneGood d x tape (n+1) k j f _ at h
    have hk:k=n:=by
      by_contra hne
      have hlt:k+1 < n+1:=by have:=h.1; omega
      have hh:=done_prefix_accepted hd h
      exact acceptance_prefix_free hlt hh hw (prefix_take tape (by omega))
    subst k
    obtain ⟨hj,hjword⟩:=acceptedAt_succ hd h.2.1 h.2.2.1
    have hidx:j-residualCount d (n+1)=i:=wordAt_injective (accepted_path d (n+1)).2.1
      hj hi (hjword.trans (h.2.2.2.1.symm.trans hp))
    have hje:j=residualCount d (n+1)+i:=by have:=h.2.1; omega
    subst j
    exact ⟨f,rfl,h⟩

def terminalLabel (d:ℕ) (s:MachineState) : Option (ZMod d) :=
  match s with
  | .done k i _ => some (cycleLabel d (residualCount d (k+1)) (i-residualCount d (k+1)))
  | _ => none

def acceptedWord (d n i:ℕ):Word := wordAt (accepted d (n+1)) i
def acceptedMate (d n:ℕ)(x:Bool)(i:ℕ):ℕ :=
  mate (accepted d (n+1)).length (residualCount d (n+1)) x i

lemma accepted_size_eq {d n:ℕ}(hd:2 ≤ d):
    (accepted d (n+1)).length=2*residualCount d n-residualCount d (n+1) := by
  rw [accepted,List.length_drop,lift_length,residual_length hd]

lemma acceptedWord_full {d n i:ℕ}(hd:2 ≤ d)(hi:i < (accepted d (n+1)).length):
    acceptedWord d n i=fullAt d n (residualCount d (n+1)+i) := by
  exact wordAt_drop hi

lemma acceptedWord_length {d n i:ℕ}(hi:i < (accepted d (n+1)).length):
    (acceptedWord d n i).length=n+1 :=
  (accepted_path d (n+1)).1 _ (wordAt_mem hi)

lemma acceptedMate_lt {d n i:ℕ}(hi:i < (accepted d (n+1)).length)(x:Bool):
    acceptedMate d n x i < (accepted d (n+1)).length := mate_lt hi x

lemma suffix_at_mate {d n i:ℕ}(hd:2 ≤ d)(x:Bool):
    suffixMate (2*residualCount d n) (residualCount d (n+1)) x (residualCount d (n+1)+i)=
      residualCount d (n+1)+acceptedMate d n x i := by
  simp [suffixMate,acceptedMate,accepted_size_eq hd]

def terminalTrace (d:ℕ)(x:Bool)(n i:ℕ):List Query :=
  (machineRun d x (bitAt (acceptedWord d n i)) (n+1)).2

/-- The genuinely queried local tape of each accepted word implements
exactly one selected matching involution: all inputs are zero except
the single delayed bit when an actual swap occurs. -/
theorem terminal_trace {d:ℕ}(hd:2 ≤ d)(x:Bool)(n i:ℕ)
    (hi:i < (accepted d (n+1)).length):
    ∃ f:Option ℕ,
      (machineRun d x (bitAt (acceptedWord d n i)) (n+1)).1=
        .done n (residualCount d (n+1)+i) f ∧
      TraceOK (bitAt (acceptedWord d n i)) (n+1) none f (terminalTrace d x n i) ∧
      (terminalTrace d x n i).length=n+1 ∧
      ∀ j, j < n+1 →
        bitAt (acceptedWord d n (acceptedMate d n x i)) j=
          (if f=some j then !bitAt (acceptedWord d n i) j
            else bitAt (acceptedWord d n i) j) := by
  let w:=acceptedWord d n i
  let tape:=bitAt w
  have hpre:tapePrefix tape (n+1)=w:=prefix_of_word (acceptedWord_length hi)
  obtain ⟨f,hstate,h⟩:=terminal_from_accept hd x tape n i hi hpre
  have htr:TraceOK tape (n+1) none f (terminalTrace d x n i):=h.2.2.2.2.1
  refine ⟨f,hstate,htr,trace_length htr,?_⟩
  intro j hj
  have hm:=h.2.2.2.2.2
  have hM:=acceptedMate_lt hi x
  cases f with
  | none =>
    change suffixMate (2*residualCount d n) (residualCount d (n+1)) x (residualCount d (n+1)+i)=residualCount d (n+1)+i at hm
    rw [suffix_at_mate hd] at hm
    have he:acceptedMate d n x i=i:=Nat.add_left_cancel hm
    simp [he]
  | some t =>
    change DiffAt (fullAt d n (residualCount d (n+1)+i))
      (fullAt d n (suffixMate (2*residualCount d n) (residualCount d (n+1)) x (residualCount d (n+1)+i))) t at hm
    rw [suffix_at_mate hd,←acceptedWord_full hd hi,←acceptedWord_full hd hM] at hm
    have hh:=hm.2.2 j (by rw [acceptedWord_length hi]; exact hj)
    simpa [eq_comm] using hh

theorem terminal_alice_label {d:ℕ}(hd:2 ≤ d)(x:Bool)(n i:ℕ)
    (hi:i < (accepted d (n+1)).length):
    terminalLabel d (machineRun d x (bitAt (acceptedWord d n i)) (n+1)).1=
      some (cycleLabel d (residualCount d (n+1)) i) := by
  obtain ⟨f,hf,_⟩:=terminal_trace hd x n i hi
  rw [hf]
  simp [terminalLabel]

/-- The Bob query strategy is literal: read labels 0,1,..., each with
the external input y, and halt as soon as the chronological tapePrefix
belongs to an accepted group. His decoding uses only its local rank. -/
def bobIndex (d n:ℕ)(y:Bool)(i:ℕ):ℕ :=
  if y then acceptedMate d n false i else i

def bobLabel (d n:ℕ)(y:Bool)(i:ℕ):ZMod d :=
  cycleLabel d (residualCount d (n+1)) (bobIndex d n y i)

def bobHalt (d:ℕ)(tape:ℕ→Bool)(n:ℕ):Prop :=
  tapePrefix tape n∈accepted d n

theorem bob_first_halt {d:ℕ}(n i:ℕ)(hi:i < (accepted d (n+1)).length):
    bobHalt d (bitAt (acceptedWord d n i)) (n+1) ∧
      ∀ m < n+1,¬bobHalt d (bitAt (acceptedWord d n i)) m := by
  have hz:tapePrefix (bitAt (acceptedWord d n i)) (n+1)=acceptedWord d n i:=
    prefix_of_word (acceptedWord_length hi)
  have hw:acceptedWord d n i∈accepted d (n+1):=wordAt_mem hi
  have hfull:tapePrefix (bitAt (acceptedWord d n i)) (n+1)∈accepted d (n+1):=by
    rw [hz]; exact hw
  refine ⟨hfull,?_⟩
  intro m hm h
  exact acceptance_prefix_free hm h hfull (prefix_take _ (by omega))

def bobWordIndex (d n:ℕ)(x y:Bool)(i:ℕ):ℕ :=
  if y then acceptedMate d n x i else i

def bobWord (d n:ℕ)(x y:Bool)(i:ℕ):Word :=
  acceptedWord d n (bobWordIndex d n x y i)

lemma bobWordIndex_lt {d n i:ℕ}(hi:i < (accepted d (n+1)).length)(x y:Bool):
    bobWordIndex d n x y i < (accepted d (n+1)).length := by
  cases y
  · exact hi
  · exact acceptedMate_lt hi x

def rawBit (q:Query)(y:Bool):Bool := if q.input && y then !q.output else q.output

theorem terminal_physical_bits {d:ℕ}(hd:2 ≤ d)(x y:Bool)(n i:ℕ)
    (hi:i < (accepted d (n+1)).length):
    (∀ j,j < n+1→∃ q∈terminalTrace d x n i,q.label=j) ∧
    (∀ q∈terminalTrace d x n i,q.label < n+1 ∧
      bitAt (bobWord d n x y i) q.label=rawBit q y) := by
  obtain ⟨f,_,htr,_,hf⟩:=terminal_trace hd x n i hi
  refine ⟨?_,?_⟩
  · intro j hj
    have hmem:j∈(terminalTrace d x n i).map Query.label:=
      (htr.2.1 j).mpr ⟨hj,by simp⟩
    exact List.mem_map.mp hmem
  · intro q hq
    have hm:q.label∈(terminalTrace d x n i).map Query.label:=
      List.mem_map.mpr ⟨q,hq,rfl⟩
    have hj:=((htr.2.1 q.label).mp hm).1
    obtain ⟨hout,hin⟩:=htr.2.2 q hq
    refine ⟨hj,?_⟩
    cases y
    · simp [bobWord,bobWordIndex,rawBit,hout]
    · rw [show bobWord d n x true i=acceptedWord d n (acceptedMate d n x i) from rfl,
        hf _ hj]
      simp [rawBit,hout,hin]

/-- Compatibility of two actual local stopped transcripts under the
independent PR-box constraints. Only labels queried on both sides
impose a parity constraint; a one-sided query has its fair marginal. -/
def rawCompatible (tr:List Query)(v:Word)(y:Bool):Prop :=
  ∀ q∈tr,q.label < v.length→bitAt v q.label=rawBit q y

lemma bit_take {w:Word}{m j:ℕ}(hj:j < (w.take m).length):
    bitAt (w.take m) j=bitAt w j := by
  unfold bitAt
  rw [List.getD_eq_getElem _ _ hj,List.getD_eq_getElem _ _ (by
    have:=List.length_take_le' m w; omega)]
  simp

/-- No raw pair of compatible terminal branches can have different
stopping depths. On the correct depth its entire Bob word is uniquely
the selected accepted matching (or the identity at input zero). -/
theorem raw_terminal_unique {d:ℕ}(hd:2 ≤ d)(x y:Bool)(n i m j:ℕ)
    (hi:i < (accepted d (n+1)).length)(hj:j < (accepted d (m+1)).length):
    rawCompatible (terminalTrace d x n i) (acceptedWord d m j) y ↔
      m=n ∧ acceptedWord d m j=bobWord d n x y i := by
  have hP:=terminal_physical_bits hd x y n i hi
  let v:=acceptedWord d m j
  let w:=bobWord d n x y i
  have hv:v.length=m+1:=acceptedWord_length hj
  have hw:w.length=n+1:=acceptedWord_length (bobWordIndex_lt hi x y)
  have hvm:v∈accepted d (m+1):=wordAt_mem hj
  have hwm:w∈accepted d (n+1):=wordAt_mem (bobWordIndex_lt hi x y)
  constructor
  · intro h
    have hbits:∀ k,k < n+1→k < m+1→bitAt v k=bitAt w k:=by
      intro k hk hn
      obtain ⟨q,hq,he⟩:=hP.1 k hk
      rw [←he]
      exact (h q hq (by rw [hv,he]; exact hn)).trans (hP.2 q hq).2.symm
    have hem:m=n:=by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt|hlt
      · have hmn:m+1≤n+1:=by omega
        have hpre:w.take (m+1)=v:=by
          apply word_eq_of_bits (by rw [List.length_take,hw,hv,Nat.min_eq_left hmn])
          intro k hk
          rw [bit_take hk]
          have hl:k < m+1:=by
            simpa only [List.length_take,hw,Nat.min_eq_left hmn] using hk
          exact (hbits k (by omega) hl).symm
        exact acceptance_prefix_free (by omega : m+1 < n+1) hvm hwm hpre
      · have hnm:n+1≤m+1:=by omega
        have hpre:v.take (n+1)=w:=by
          apply word_eq_of_bits (by rw [List.length_take,hv,hw,Nat.min_eq_left hnm])
          intro k hk
          rw [bit_take hk]
          have hl:k < n+1:=by
            simpa only [List.length_take,hv,Nat.min_eq_left hnm] using hk
          exact hbits k hl (by omega)
        exact acceptance_prefix_free (by omega : n+1 < m+1) hwm hvm hpre
    refine ⟨hem,?_⟩
    change v=w
    apply word_eq_of_bits (by omega)
    intro k hk
    exact hbits k (by omega) (by omega)
  · rintro ⟨_,he⟩
    intro q hq _
    rw [he]
    exact (hP.2 q hq).2

#print axioms terminal_from_accept
#print axioms terminal_trace
#print axioms terminal_physical_bits
#print axioms raw_terminal_unique
end OptimalModPR
