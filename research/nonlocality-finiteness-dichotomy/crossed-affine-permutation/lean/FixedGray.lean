module
public import DelayedInvariant
public import TerminalMachine

@[expose] public section
noncomputable section
namespace FixedPermutation
open OptimalModPR
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Using an alphabet larger than all prefixes prevents the earlier
strict delayed-bit machine from accepting before the desired fixed
resource depth. Its residual path is the full binary reflected Gray path. -/
def largeAlphabet (n:ℕ):ℕ:=2^n+1

lemma largeAlphabet_ge (n:ℕ):2≤largeAlphabet n:=by
  unfold largeAlphabet
  have h:0<2^n:=pow_pos (by decide) _
  omega

lemma residual_full {n m:ℕ}(hm:m≤n):
    residualCount (largeAlphabet n) m=2^m:=by
  unfold residualCount largeAlphabet
  apply Nat.mod_eq_of_lt
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hm) (Nat.lt_succ_self _)

def fullPath (n:ℕ):List Word:=residual (largeAlphabet n) n

lemma fullPath_length (n:ℕ):(fullPath n).length=2^n:=by
  rw [fullPath,residual_length (largeAlphabet_ge n),residual_full le_rfl]

lemma fullPath_path (n:ℕ):PathOK (fullPath n) n:=residual_path _ _

/-- Keep an arbitrary specified subset of adjacent path edges.
The sole pending bit in the strict earlier machine is resolved
with input one exactly if its matching edge is retained. -/
def keptMate (n:ℕ)(keep:ℕ → Bool)(x:Bool)(i:ℕ):ℕ:=
  if keep (min i (mate (2^n) 0 x i)) then mate (2^n) 0 x i else i

lemma keptMate_lt {n i:ℕ}(hi:i<2^n)(keep:ℕ → Bool)(x:Bool):
    keptMate n keep x i<2^n:=by
  unfold keptMate
  split_ifs
  · exact mate_lt hi _
  · exact hi

lemma keptMate_inv {n i:ℕ}(hi:i<2^n)(keep:ℕ → Bool)(x:Bool):
    keptMate n keep x (keptMate n keep x i)=i:=by
  unfold keptMate
  by_cases h:keep (min i (mate (2^n) 0 x i))=true
  · rw [ite_eq_left h,mate_involutive hi]
    rw [min_comm]
    rw [ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right h]

/-- Actual last local instruction. No remote data or unqueried bit
is used to decide whether to send one: the retained-edge flag is
known before requesting the pending bit. -/
def finalMatch (n:ℕ)(keep:ℕ → Bool):MachineState → Script
  | .known i => .finish (.done n i none)
  | .waiting i t lo => .ask t (keep i)
      (fun b => .finish (.done n (pick i lo b) (if keep i then some t else none)))
  | .done n' i f => .finish (.done n' i f)

def fixedRun (n:ℕ)(keep:ℕ → Bool)(x:Bool)(tape:ℕ → Bool):MachineState×List Query:=
  let r:=machineRun (largeAlphabet n) x tape n
  let s:=(finalMatch n keep r.1).execute tape
  (s.1,r.2++s.2)

def FixedGood (n:ℕ)(keep:ℕ → Bool)(x:Bool)(tape:ℕ → Bool)
    (s:MachineState)(tr:List Query):Prop:=
  ∃ (i:ℕ)(f:Option ℕ),s=.done n i f∧i<2^n∧
    tapePrefix tape n=wordAt (fullPath n) i∧TraceOK tape n none f tr∧
    match f with
    | none => keptMate n keep x i=i
    | some t => DiffAt (wordAt (fullPath n) i)
        (wordAt (fullPath n) (keptMate n keep x i)) t

lemma pick_waiting_prefix {n d i t:ℕ}{x:Bool}{lo:Bool}{tape:ℕ → Bool}{tr:List Query}
    (hd:2≤d)(h:WaitingGood d x tape n i t lo tr):
    tapePrefix tape n=resAt d n (pick i lo (tape t)):=by
  have ht:t<n:=by
    have hb:=h.2.2.1.2.1
    rwa [resAt_length hd (by have:=h.1;omega)] at hb
  have hb:=prefix_bit tape ht
  rcases h.2.2.2.2.1 with hp|hp
  · have he:tape t=lo:=by rw [hp,h.2.2.2.1] at hb;exact hb.symm
    simp [pick,he,hp]
  · have hf:bitAt (resAt d n (i+1)) t= !lo:=by
      simpa [h.2.2.2.1] using h.2.2.1.2.2 t h.2.2.1.2.1
    have he:tape t= !lo:=by rw [hp,hf] at hb;exact hb.symm
    have hn:tape t≠lo:=by rw [he];cases lo <;> decide
    simp [pick,hn,hp]

/-- Every tape uses all n actual labels exactly once, in the recorded
local order. Its sole nonzero PR input, if any, flips its raw word
to the chosen retained Gray mate. -/
theorem fixed_run_good (n:ℕ)(keep:ℕ → Bool)(x:Bool)(tape:ℕ → Bool):
    FixedGood n keep x tape (fixedRun n keep x tape).1 (fixedRun n keep x tape).2:=by
  let d:=largeAlphabet n
  have hd:2≤d:=largeAlphabet_ge n
  let r:=machineRun d x tape n
  have hg:StateGood d x tape n r.1 r.2:=machineRun_good hd x tape n
  have hR:residualCount d n=2^n:=residual_full le_rfl
  cases hs:r.1 with
  | known i =>
    rw [hs] at hg
    change KnownGood d x tape n i r.2 at hg
    obtain ⟨hi,hpre,hm,htr⟩:=hg
    have hi':i<2^n:=by rwa [hR] at hi
    have hm':mate (2^n) 0 x i=i:=by rwa [hR] at hm
    refine ⟨i,none,?_,hi',hpre,?_,?_⟩
    · simp [fixedRun,r,d,hs,finalMatch,Script.execute]
    · simpa [fixedRun,r,d,hs,finalMatch,Script.execute] using htr
    · simp [keptMate,hm']
  | waiting i t lo =>
    rw [hs] at hg
    change WaitingGood d x tape n i t lo r.2 at hg
    have hi:i+1<2^n:=by
      have h:=hg.1
      rwa [hR] at h
    have ht:t<n:=by
      have h:=hg.2.2.1.2.1
      rwa [resAt_length hd (by have:=hg.1;omega)] at h
    let j:=pick i lo (tape t)
    let f:=if keep i then some t else none
    have hj:j=i∨j=i+1:=pick_cases i lo _
    have hjlt:j<2^n:=by rcases hj with h|h <;> omega
    have hpre:tapePrefix tape n=resAt d n j:=pick_waiting_prefix hd hg
    have htr:=trace_fill ht hg.2.2.2.2.2 (keep i)
    have hm:mate (2^n) 0 x i=i+1∧mate (2^n) 0 x (i+1)=i:=
      mate_edge hi x (by simpa using hg.2.1)
    have hdiff:DiffAt (resAt d n i) (resAt d n (i+1)) t:=hg.2.2.1
    refine ⟨j,f,?_,hjlt,hpre,?_,?_⟩
    · simp [fixedRun,r,d,hs,finalMatch,Script.execute,j,f]
    · simpa [fixedRun,r,d,hs,finalMatch,Script.execute,f] using htr
    · by_cases hk:keep i=true
      · simp only [f,ite_eq_left hk]
        rcases hj with he|he
        · rw [he]
          have hmin:min i (i+1)=i:=by omega
          simpa [keptMate,hm.1,hmin,hk,fullPath,d,resAt] using hdiff
        · rw [he]
          have hmin:min (i+1) i=i:=by omega
          simpa [keptMate,hm.2,hmin,hk,fullPath,d,resAt] using diff_symm hdiff
      · simp only [f,ite_eq_right hk]
        rcases hj with he|he
        · rw [he];simp [keptMate,hm.1,show min i (i+1)=i by omega,hk]
        · rw [he];simp [keptMate,hm.2,show min (i+1) i=i by omega,hk]
  | done k i f =>
    rw [hs] at hg
    change DoneGood d x tape n k i f r.2 at hg
    have hk:k+1≤n:=hg.1
    have h0:residualCount d k=2^k:=residual_full (by omega : k≤n)
    have h1:residualCount d (k+1)=2^(k+1):=residual_full hk
    have hcut:=hg.2.1
    have hi:=hg.2.2.1
    rw [h0] at hi
    rw [h1,pow_succ'] at hcut
    omega

/-- Bob's actual matching output word, reconstructed from the unique
labelled fair Alice tape and the literal PR equations with all his
input bits equal to y. -/
def pairedTape (tape:ℕ → Bool)(f:Option ℕ)(y:Bool):ℕ → Bool:=
  fun j => Bool.xor (tape j) (decide (f=some j)&&y)

theorem raw_pair_word (n:ℕ)(keep:ℕ → Bool)(x y:Bool)(tape:ℕ → Bool)
    (s:MachineState)(tr:List Query)
    (h:FixedGood n keep x tape s tr):
    ∃ i f,s=.done n i f∧i<2^n∧
      tapePrefix tape n=wordAt (fullPath n) i∧
      TraceOK tape n none f tr∧
      tapePrefix (pairedTape tape f y) n=
        wordAt (fullPath n) (if y then keptMate n keep x i else i) := by
  obtain ⟨i,f,hs,hi,hpre,htr,hm⟩:=h
  refine ⟨i,f,hs,hi,hpre,htr,?_⟩
  have hlen (j:ℕ)(hj:j<2^n):(wordAt (fullPath n) j).length=n:=
    (fullPath_path n).1 _ (wordAt_mem (by rw [fullPath_length];exact hj))
  cases y
  · simp only [Bool.false_eq_true,ite_false]
    apply word_eq_of_bits (by rw [prefix_length,hlen i hi])
    intro j hj
    rw [prefix_length] at hj
    rw [prefix_bit _ hj,pairedTape,Bool.and_false,Bool.xor_false,←prefix_bit tape hj,hpre]
  · simp only [ite_true]
    let j:=keptMate n keep x i
    have hj:j<2^n:=keptMate_lt hi keep x
    apply word_eq_of_bits (by rw [prefix_length,hlen j hj])
    intro k hk
    rw [prefix_length] at hk
    rw [prefix_bit _ hk,pairedTape,Bool.and_true,←prefix_bit tape hk,hpre]
    cases f with
    | none =>
      change j=i at hm
      simp [j,hm]
    | some t =>
      have he:=hm.2.2 k (by rw [hlen i hi];exact hk)
      rw [he]
      by_cases hkt:k=t
      · simp [hkt,Bool.xor_true,Bool.xor_false]
      · simp [hkt,Ne.symm hkt,Bool.xor_true,Bool.xor_false]

#print axioms fixed_run_good
#print axioms raw_pair_word
end FixedPermutation
