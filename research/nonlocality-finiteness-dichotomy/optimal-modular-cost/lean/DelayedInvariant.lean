module
public import DelayedCore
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

def fullAt (d n i:ℕ) : Word := wordAt (lift (residual d n)) i
def resAt (d n i:ℕ) : Word := wordAt (residual d n) i

lemma resAt_length {d n i:ℕ}(hd:2 ≤ d)(hi:i < residualCount d n) :
    (resAt d n i).length=n := by
  exact (residual_path d n).1 _ (wordAt_mem (by rw [residual_length hd]; exact hi))

lemma fullAt_length {d n i:ℕ}(hd:2 ≤ d)(hi:i < 2*residualCount d n) :
    (fullAt d n i).length=n+1 := by
  exact (lift_path (residual_path d n)).1 _
    (wordAt_mem (by rw [lift_length,residual_length hd]; exact hi))

lemma full_lift_word {d n i:ℕ}(hd:2 ≤ d)(hi:i < residualCount d n)(b:Bool):
    fullAt d n (upIndex (residualCount d n) i b)=resAt d n i++[b] := by
  have h:i < (residual d n).length:=by rw [residual_length hd]; exact hi
  cases b
  · exact lift_at_zero h
  · change wordAt (lift (residual d n)) (2*residualCount d n-1-i)=
      wordAt (residual d n) i++[true]
    simpa only [residual_length hd n] using lift_at_one h

lemma resAt_succ {d n i:ℕ}(hd:2 ≤ d)(hi:i < residualCount d (n+1)):
    resAt d (n+1) i=fullAt d n i := by
  unfold resAt fullAt
  change wordAt ((lift (residual d n)).take (residualCount d (n+1))) i=_
  apply wordAt_take
  change i < (residual d (n+1)).length
  rwa [residual_length hd]

lemma acceptedAt_succ {d n i:ℕ}(hd:2 ≤ d)
    (hi:residualCount d (n+1) ≤ i)(ht:i < 2*residualCount d n):
    i-residualCount d (n+1) < (accepted d (n+1)).length ∧
    wordAt (accepted d (n+1)) (i-residualCount d (n+1))=fullAt d n i := by
  have hj:i-residualCount d (n+1) < (accepted d (n+1)).length:=by
    rw [accepted,List.length_drop,lift_length,residual_length hd]
    omega
  refine ⟨hj,?_⟩
  unfold fullAt
  change wordAt ((lift (residual d n)).drop (residualCount d (n+1))) (i-residualCount d (n+1))=_
  rw [wordAt_drop hj]
  congr 1
  omega

def KnownGood (d:ℕ)(x:Bool)(tape:ℕ→Bool)(n i:ℕ)(tr:List Query):Prop :=
  i < residualCount d n ∧ tapePrefix tape n=resAt d n i ∧
  mate (residualCount d n) 0 x i=i ∧ TraceOK tape n none none tr

def WaitingGood (d:ℕ)(x:Bool)(tape:ℕ→Bool)(n i t:ℕ)(lo:Bool)
    (tr:List Query):Prop :=
  i+1 < residualCount d n ∧ i%2=color x ∧
  DiffAt (resAt d n i) (resAt d n (i+1)) t ∧
  bitAt (resAt d n i) t=lo ∧
  (tapePrefix tape n=resAt d n i ∨ tapePrefix tape n=resAt d n (i+1)) ∧
  TraceOK tape n (some t) none tr

def DoneGood (d:ℕ)(x:Bool)(tape:ℕ→Bool)(n k i:ℕ)(flip:Option ℕ)
    (tr:List Query):Prop :=
  k+1 ≤ n ∧ residualCount d (k+1) ≤ i ∧ i < 2*residualCount d k ∧
  tapePrefix tape (k+1)=fullAt d k i ∧ TraceOK tape (k+1) none flip tr ∧
  match flip with
  | none => suffixMate (2*residualCount d k) (residualCount d (k+1)) x i=i
  | some t => DiffAt (fullAt d k i)
      (fullAt d k (suffixMate (2*residualCount d k) (residualCount d (k+1)) x i)) t

def StateGood (d:ℕ)(x:Bool)(tape:ℕ→Bool)(n:ℕ)(s:MachineState)
    (tr:List Query):Prop :=
  match s with
  | .known i => KnownGood d x tape n i tr
  | .waiting i t lo => WaitingGood d x tape n i t lo tr
  | .done k i flip => DoneGood d x tape n k i flip tr

/-- In a lifted pair we can identify the actual endpoint by reading
one and only one still-unqueried label. -/
def FullPair (d:ℕ)(x:Bool)(tape:ℕ→Bool)(n i t:ℕ)(lo:Bool):Prop :=
  i+1 < 2*residualCount d n ∧ i%2=color x ∧
  DiffAt (fullAt d n i) (fullAt d n (i+1)) t ∧
  bitAt (fullAt d n i) t=lo ∧
  (tapePrefix tape (n+1)=fullAt d n i ∨ tapePrefix tape (n+1)=fullAt d n (i+1))

lemma pick_cases (i:ℕ)(lo z:Bool):pick i lo z=i ∨ pick i lo z=i+1 := by
  unfold pick
  split_ifs <;> simp

lemma fullPair_delayed_lt {d:ℕ}{x:Bool}{tape:ℕ→Bool}{n i t:ℕ}{lo:Bool}
    (hd:2 ≤ d)(h:FullPair d x tape n i t lo):t < n+1 := by
  have ht:=h.2.2.1.2.1
  rwa [fullAt_length hd (by have:=h.1; omega)] at ht

lemma pick_full_prefix {d:ℕ}{x:Bool}{tape:ℕ→Bool}{n i t:ℕ}{lo:Bool}
    (hd:2 ≤ d)(h:FullPair d x tape n i t lo):
    tapePrefix tape (n+1)=fullAt d n (pick i lo (tape t)) := by
  have ht:=fullPair_delayed_lt hd h
  have hb:=prefix_bit tape ht
  rcases h.2.2.2.2 with hp|hp
  · have he:tape t=lo:=by rw [hp,h.2.2.2.1] at hb; exact hb.symm
    simp [pick,he,hp]
  · have hf:bitAt (fullAt d n (i+1)) t = !lo:=by
      simpa [h.2.2.2.1] using h.2.2.1.2.2 t h.2.2.1.2.1
    have he:tape t= !lo:=by rw [hp,hf] at hb; exact hb.symm
    have hn:tape t≠lo:=by rw [he]; cases lo <;> decide
    simp [pick,hn,hp]

/-- Realize the two retained/accepted endpoint cases and the single
cut-edge case. The latter reads with input zero, so no accepted word
is mapped across the residual/accepted boundary. -/
theorem resolve_good {d:ℕ}{x:Bool}{tape:ℕ→Bool}{n i t:ℕ}{lo:Bool}{tr:List Query}
    (hd:2 ≤ d)(h:FullPair d x tape n i t lo)
    (htr:TraceOK tape (n+1) (some t) none tr):
    StateGood d x tape (n+1) ((resolve d n i t lo).execute tape).1
      (tr++((resolve d n i t lo).execute tape).2) := by
  have ht:=fullPair_delayed_lt hd h
  have hp:=pick_full_prefix hd h
  obtain ⟨hlt,hcol,hdiff,hlo,hpre⟩:=h
  let c:=residualCount d (n+1)
  let T:=2*residualCount d n
  let j:=pick i lo (tape t)
  have hc:T ≥ c:=residue_step_le d n
  have hJ:j=i ∨ j=i+1:=pick_cases _ _ _
  have hm:=mate_edge (start:=0) hlt x (by simpa using hcol)
  by_cases hboth:i+1 < c
  · have hi:i < c:=by omega
    simp only [resolve,show i+1 < residualCount d (n+1) from hboth,ite_true,Script.execute,
      List.append_nil,StateGood]
    refine ⟨hboth,hcol,?_,?_,?_,htr⟩
    · rwa [resAt_succ hd hi,resAt_succ hd hboth]
    · rwa [resAt_succ hd hi]
    · rwa [resAt_succ hd hi,resAt_succ hd hboth]
  · by_cases hacc:c ≤ i
    · have hnot:¬i+1 < residualCount d (n+1):=hboth
      have hyes:residualCount d (n+1) ≤ i:=hacc
      simp only [resolve,ite_eq_right hnot,ite_eq_left hyes,Script.execute,
        List.append_nil,StateGood]
      change DoneGood d x tape (n+1) n j (some t) (tr++[⟨t,true,tape t⟩])
      have hjlo:c ≤ j:=by rcases hJ with hh|hh <;> omega
      have hjhi:j < T:=by rcases hJ with hh|hh <;> omega
      refine ⟨le_rfl,hjlo,hjhi,hp,by simpa using trace_fill ht htr true,?_⟩
      have hs0:suffixMate T c x i=i+1:=by
        rw [suffix_mate_formula (by omega) hacc,hm.1,ite_eq_left (by omega)]
      have hs1:suffixMate T c x (i+1)=i:=by
        rw [suffix_mate_formula hlt (by omega),hm.2,ite_eq_left hacc]
      change DiffAt (fullAt d n j) (fullAt d n (suffixMate T c x j)) t
      rcases hJ with hj|hj
      · rwa [hj,hs0]
      · rw [hj,hs1]
        exact diff_symm hdiff
    · have hce:c=i+1:=by omega
      have hnot:¬i+1 < residualCount d (n+1):=hboth
      have hno:¬residualCount d (n+1) ≤ i:=hacc
      by_cases hlow:j < c
      · have hj:j=i:=by rcases hJ with hh|hh <;> omega
        have hsel:pick i lo (tape t) < residualCount d (n+1):=hlow
        simp only [resolve,ite_eq_right hnot,ite_eq_right hno,Script.execute,
          ite_eq_left hsel,List.append_nil,StateGood]
        change KnownGood d x tape (n+1) j (tr++[⟨t,false,tape t⟩])
        refine ⟨hlow,?_,?_,by simpa using trace_fill ht htr false⟩
        · rwa [resAt_succ hd hlow]
        · rw [hj]
          exact residual_cut_unmatched hlt hce x hcol
      · have hj:j=i+1:=by rcases hJ with hh|hh <;> omega
        have hsel:¬pick i lo (tape t) < residualCount d (n+1):=hlow
        simp only [resolve,ite_eq_right hnot,ite_eq_right hno,Script.execute,
          ite_eq_right hsel,List.append_nil,StateGood]
        change DoneGood d x tape (n+1) n j none (tr++[⟨t,false,tape t⟩])
        have hjlo:c ≤ j:=by omega
        have hjhi:j < T:=by omega
        refine ⟨le_rfl,hjlo,hjhi,hp,by simpa using trace_fill ht htr false,?_⟩
        change suffixMate T c x j=j
        rw [hj,suffix_mate_formula hlt (by omega),hm.2,ite_eq_right hacc]

/-- At the middle join the fresh bit distinguishes the two reflected
copies, before it is actually requested. -/
lemma join_fullPair {d:ℕ}{x:Bool}{tape:ℕ→Bool}{n i:ℕ}{tr:List Query}
    (hd:2 ≤ d)(h:KnownGood d x tape n i tr)
    (hj:i+1=residualCount d n ∧ i%2=color x):
    FullPair d x tape n i n false := by
  have hi:=h.1
  have h0:fullAt d n i=resAt d n i++[false]:=full_lift_word hd hi false
  have h1:fullAt d n (i+1)=resAt d n i++[true]:=by
    have he:upIndex (residualCount d n) i true=i+1:=by simp [upIndex]; omega
    simpa only [he] using full_lift_word hd hi true
  have hlen:=resAt_length hd hi
  refine ⟨by omega,hj.2,?_,?_,?_⟩
  · rw [h0,h1]
    simpa only [hlen] using diff_snoc_flip (resAt d n i)
  · rw [h0]
    simpa only [hlen] using bit_snoc_last (resAt d n i) false
  · rw [tapePrefix,h.2.1,h0,h1]
    cases tape n <;> simp

/-- An old delayed edge lifts to an adjacent same-colour edge on
either reflected half. The orientation bit changes exactly on the
reverse half; all other already-read labels agree. -/
lemma waiting_fullPair {d:ℕ}{x:Bool}{tape:ℕ→Bool}{n i t:ℕ}{lo:Bool}{tr:List Query}
    (hd:2 ≤ d)(h:WaitingGood d x tape n i t lo tr):
    FullPair d x tape n (upEdge (residualCount d n) i (tape n)) t
      (if tape n then !lo else lo) := by
  obtain ⟨hlt,hcol,hdiff,hlo,hpre,_⟩:=h
  have hi:i < residualCount d n:=by omega
  have ht:t < n:=by
    have hh:=hdiff.2.1
    rwa [resAt_length hd hi] at hh
  cases hb:tape n
  · have h0:fullAt d n i=resAt d n i++[false]:=full_lift_word hd hi false
    have h1:fullAt d n (i+1)=resAt d n (i+1)++[false]:=full_lift_word hd hlt false
    change FullPair d x tape n i t lo
    refine ⟨by omega,hcol,?_,?_,?_⟩
    · rw [h0,h1]; exact diff_snoc_same hdiff false
    · rw [h0,bit_snoc_old _ _ hdiff.2.1,hlo]
    · rw [tapePrefix,hb,h0,h1]
      rcases hpre with hh|hh
      · left; rw [hh]
      · right; rw [hh]
  · let l:=2*residualCount d n-2-i
    have he0:upIndex (residualCount d n) (i+1) true=l:=by simp [upIndex,l]; omega
    have he1:upIndex (residualCount d n) i true=l+1:=by simp [upIndex,l]; omega
    have h0:fullAt d n l=resAt d n (i+1)++[true]:=by
      simpa only [he0] using full_lift_word hd hlt true
    have h1:fullAt d n (l+1)=resAt d n i++[true]:=by
      simpa only [he1] using full_lift_word hd hi true
    change FullPair d x tape n l t (!lo)
    have hlt' : l+1 < 2*residualCount d n:=by dsimp [l]; omega
    have hc:l%2=color x:=by dsimp [l]; omega
    refine ⟨hlt',hc,?_,?_,?_⟩
    · rw [h0,h1]; exact diff_snoc_same (diff_symm hdiff) true
    · rw [h0,bit_snoc_old _ _ (diff_symm hdiff).2.1]
      simpa [hlo] using hdiff.2.2 t hdiff.2.1
    · rw [tapePrefix,hb,h0,h1]
      rcases hpre with hh|hh
      · right; rw [hh]
      · left; rw [hh]

/-- The unpaired case makes just the new zero-input query. -/
theorem known_step_good {d:ℕ}{x:Bool}{tape:ℕ→Bool}{n i:ℕ}{tr:List Query}
    (hd:2 ≤ d)(h:KnownGood d x tape n i tr):
    StateGood d x tape (n+1) ((machineStep d x n (.known i)).execute tape).1
      (tr++((machineStep d x n (.known i)).execute tape).2) := by
  by_cases hj:i+1=residualCount d n ∧ i%2=color x
  · simp only [machineStep,ite_eq_left hj]
    exact resolve_good hd (join_fullPair hd h hj) (trace_delay h.2.2.2)
  · let j:=upIndex (residualCount d n) i (tape n)
    have hlt:j < 2*residualCount d n:=up_index_lt h.1 _
    have hfull:tapePrefix tape (n+1)=fullAt d n j:=by
      rw [tapePrefix,h.2.1,full_lift_word hd h.1]
    have hm:mate (2*residualCount d n) 0 x j=j:=unmatched_lift h.1 x _ h.2.2.1 hj
    have ht:=trace_fresh h.2.2.2 (by simp : (none:Option ℕ)≠some n)
    have hc:=residue_step_le d n
    by_cases hjc:j < residualCount d (n+1)
    · have hsel:upIndex (residualCount d n) i (tape n) < residualCount d (n+1):=hjc
      simp only [machineStep,ite_eq_right hj,Script.execute,ite_eq_left hsel,
        List.append_nil,StateGood]
      change KnownGood d x tape (n+1) j (tr++[⟨n,false,tape n⟩])
      exact ⟨hjc,by rwa [resAt_succ hd hjc],residual_unmatched hjc hc x hm,ht⟩
    · have hsel:¬upIndex (residualCount d n) i (tape n) < residualCount d (n+1):=hjc
      simp only [machineStep,ite_eq_right hj,Script.execute,ite_eq_right hsel,
        List.append_nil,StateGood]
      change DoneGood d x tape (n+1) n j none (tr++[⟨n,false,tape n⟩])
      have hcut:residualCount d (n+1) ≤ j:=by omega
      refine ⟨le_rfl,hcut,hlt,hfull,ht,?_⟩
      change suffixMate (2*residualCount d n) (residualCount d (n+1)) x j=j
      rw [suffix_mate_formula hlt hcut,hm,ite_eq_left hcut]

/-- The inherited-pair case reads the new bit with zero input, then
executes the finite local resolve tree. No unqueried bit other than
the indicated delayed label is ever inspected. -/
theorem waiting_step_good {d:ℕ}{x:Bool}{tape:ℕ→Bool}{n i t:ℕ}{lo:Bool}{tr:List Query}
    (hd:2 ≤ d)(h:WaitingGood d x tape n i t lo tr):
    StateGood d x tape (n+1) ((machineStep d x n (.waiting i t lo)).execute tape).1
      (tr++((machineStep d x n (.waiting i t lo)).execute tape).2) := by
  have hlt:=h.1
  have ht:t < n:=by
    have hh:=h.2.2.1.2.1
    rwa [resAt_length hd (by omega)] at hh
  have htr:=trace_fresh h.2.2.2.2.2 (by simp; omega : some t≠some n)
  have hg:=resolve_good hd (waiting_fullPair hd h) htr
  simp only [machineStep,Script.execute]
  rw [←List.append_assoc]
  exact hg

theorem step_good {d:ℕ}{x:Bool}{tape:ℕ→Bool}{n:ℕ}{s:MachineState}{tr:List Query}
    (hd:2 ≤ d)(h:StateGood d x tape n s tr):
    StateGood d x tape (n+1) ((machineStep d x n s).execute tape).1
      (tr++((machineStep d x n s).execute tape).2) := by
  cases s with
  | known i => exact known_step_good hd h
  | waiting i t lo => exact waiting_step_good hd h
  | done k i f =>
    simp only [machineStep,Script.execute,List.append_nil,StateGood]
    exact ⟨by have:=h.1; omega,h.2⟩

/-- Full raw adaptive query invariant for every tape, every depth,
and every alphabet size d ≥ 2. In particular no label is ever repeated. -/
theorem machineRun_good {d:ℕ}(hd:2 ≤ d)(x:Bool)(tape:ℕ→Bool)(n:ℕ):
    StateGood d x tape n (machineRun d x tape n).1 (machineRun d x tape n).2 := by
  induction n with
  | zero =>
    have hR:residualCount d 0=1:=by simp [residualCount,Nat.mod_eq_of_lt (by omega : 1 < d)]
    change KnownGood d x tape 0 0 []
    refine ⟨by omega,rfl,?_,trace_zero tape⟩
    rw [hR]
    cases x <;> simp [mate,color]
  | succ n ih => exact step_good hd ih

#print axioms resolve_good
#print axioms waiting_step_good
#print axioms machineRun_good
end OptimalModPR
