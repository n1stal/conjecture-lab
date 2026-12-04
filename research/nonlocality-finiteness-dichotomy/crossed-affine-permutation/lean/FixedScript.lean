module
public import BinaryRaw
public import CycleReadout

@[expose] public section
noncomputable section
namespace FixedPermutation
open FiniteQuantumNoUnit OptimalModPR
open Equiv
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Compile the earlier finite state loop into a literal finite branching
local script, choosing each next label only from previously read outputs. -/
def scriptBind (s:Script)(k:MachineState → Script):Script  := 
  match s with
  | .finish a => k a
  | .ask j x h => .ask j x (fun b => scriptBind (h b) k)

lemma bind_execute (s:Script)(k:MachineState → Script)(a:Tape):
    (scriptBind s k).execute a=
      let r := s.execute a
      let u := (k r.1).execute a
      (u.1,r.2++u.2)  :=  by
  induction s with
  | finish a' => simp [scriptBind,Script.execute]
  | ask j x h ih => 
    simp only [scriptBind,Script.execute,ih,List.append_assoc]

def loopScript (d:ℕ)(x:Bool):ℕ → Script
  | 0 => .finish (.known 0)
  | m+1 => scriptBind (loopScript d x m) (machineStep d x m)

lemma loop_execute (d:ℕ)(x:Bool)(a:Tape)(m:ℕ):
    (loopScript d x m).execute a=machineRun d x a m  :=  by
  induction m with
  | zero => rfl
  | succ m ih => rw [loopScript,bind_execute,ih];rfl

def fixedScript (n:ℕ)(keep:ℕ → Bool)(x:Bool):Script  := 
  scriptBind (loopScript (largeAlphabet n) x n) (finalMatch n keep)

lemma fixed_execute (n:ℕ)(keep:ℕ → Bool)(x:Bool)(a:Tape):
    (fixedScript n keep x).execute a=fixedRun n keep x a := by
  rw [fixedScript,bind_execute,loop_execute]
  rfl

def scriptTree {C:Type}(read:MachineState → C):Script → BTree C
  | .finish s => .leaf (read s)
  | .ask j x h => .query j x (fun b => scriptTree read (h b))

lemma scriptTree_output {C:Type}(read:MachineState → C)(s:Script)(a:Tape):
    output (scriptTree read s) a=read (s.execute a).1 := by
  induction s with
  | finish u => rfl
  | ask j x h ih => simp [scriptTree,output,Script.execute,ih]

lemma scriptTree_trace {C:Type}(read:MachineState → C)(s:Script)(a:Tape):
    trace (scriptTree read s) a=(s.execute a).2 := by
  induction s with
  | finish u => rfl
  | ask j x h ih => simp [scriptTree,trace,Script.execute,ih]

lemma trace_agree {C:Type}(t:BTree C)(a b:Tape)
    (h:∀ j∈(trace t a).map Query.label,a j=b j):
    trace t a=trace t b  :=  by
  induction t with
  | leaf o => rfl
  | query j x k ih => 
    have hj:a j=b j := h j (by simp [trace])
    have hh:∀ i∈(trace (k (a j)) a).map Query.label,a i=b i := by
      intro i hi
      exact h i (by simp [trace,hi])
    simp only [trace,hj]
    rw [←hj,ih (a j) hh,hj]

/-- All actual traces of a finite local instruction tree lie in R
and never repeat a label iff its branches can only request unused
labels. Necessity of the latter condition is proved, not assumed for
the compiled Gray machine. -/
lemma wf_of_traces {C:Type}(t:BTree C)(R:Finset ℕ)
    (h:∀ a:Tape,((trace t a).map Query.label).Nodup ∧
      ∀ j∈(trace t a).map Query.label,j∈R):WF R t  :=  by
  induction t generalizing R with
  | leaf o => trivial
  | query r x k ih => 
    have hr:r∈R := (h (fun _ => false)).2 r (by simp [trace])
    refine ⟨hr,fun z => ih z (R.erase r) ?_⟩
    intro a
    let b := Function.update a r z
    have hb:b r=z := Function.update_self _ _ _
    have hn: (r::(trace (k z) b).map Query.label).Nodup := by
      simpa only [trace,List.map_cons,hb] using (h b).1
    have hx:r∉(trace (k z) b).map Query.label := (List.nodup_cons.mp hn).1
    have ht:trace (k z) b=trace (k z) a := by
      apply trace_agree
      intro j hj
      have hne : j ≠ r := by intro he;subst j;exact hx hj
      exact Function.update_of_ne hne _ _
    rw [←ht]
    refine ⟨(List.nodup_cons.mp hn).2,?_⟩
    intro j hj
    apply Finset.mem_erase.mpr
    refine ⟨?_,?_⟩
    · intro he;subst j;exact hx hj
    · exact (h b).2 j (by simp [trace,hb,hj])

lemma trace_input {C:Type}(t:BTree C)(a:Tape)
    (hn:((trace t a).map Query.label).Nodup)(q:Query)(hq:q∈trace t a):
    inputs t a q.label=q.input  :=  by
  induction t with
  | leaf o => simp [trace] at hq
  | query r x k ih => 
    simp only [trace,List.mem_cons] at hq
    have hn':(r::(trace (k (a r)) a).map Query.label).Nodup := hn
    rcases hq with he|he
    · subst q
      simp [inputs]
    · have hr:q.label≠r := by
        intro hqr
        exact (List.nodup_cons.mp hn').1 (List.mem_map.mpr ⟨q,he,hqr⟩)
      rw [inputs,Function.update_of_ne hr]
      exact ih (a r) (List.nodup_cons.mp hn').2 he

def doneRank : MachineState → ℕ
  | .done _ i _ => i
  | _ => 0

def aliceTree {C:Type}[Fintype C][Nonempty C][DecidableEq C]
    (π:Perm C)(bs:List (Orbit π))(n:ℕ)(x:Bool):BTree C  := 
  scriptTree (fun s => readBlock (orbLen π) (orbRead π) bs 0 (doneRank s))
    (fixedScript n (blockKeep (orbLen π) bs) x)

lemma aliceTree_wf {C:Type}[Fintype C][Nonempty C][DecidableEq C]
    (π:Perm C)(bs:List (Orbit π))(n:ℕ)(x:Bool):
    WF (Finset.range n) (aliceTree π bs n x) := by
  apply wf_of_traces
  intro a
  simp only [aliceTree,scriptTree_trace,fixed_execute]
  obtain ⟨i,f,hs,hi,hpre,htr,hm⟩ := fixed_run_good n (blockKeep (orbLen π) bs) x a
  refine ⟨htr.1,?_⟩
  intro j hj
  exact Finset.mem_range.mpr ((htr.2.1 j).mp hj).1

lemma alice_tree_exact {C:Type}[Fintype C][Nonempty C][DecidableEq C]
    (π:Perm C)(bs:List (Orbit π))(n:ℕ)(x:Bool)(a:Tape):
    ∃ (i:Fin (2^n))(f:Option ℕ),tapeAt n i=restrict a ∧
      output (aliceTree π bs n x) a=readBlock (orbLen π) (orbRead π) bs 0 i.val ∧
      (∀ j,j < n → inputs (aliceTree π bs n x) a j=decide (f=some j)) ∧
      ∀ y,tapeAt n ⟨if y then keptMate n (blockKeep (orbLen π) bs) x i.val else i.val,
        by split_ifs;exact keptMate_lt i.isLt _ _;exact i.isLt⟩=
        restrict (pairedTape a f y)  :=  by
  let keep := blockKeep (orbLen π) bs
  let u := fixedRun n keep x a
  have hg:FixedGood n keep x a u.1 u.2 := fixed_run_good n keep x a
  obtain ⟨j,f,hs,hj,hpre,htr,hm⟩ := hg
  refine ⟨⟨j,hj⟩,f,tapeAt_rank hj hpre,?_,?_,?_⟩
  · rw [aliceTree,scriptTree_output,fixed_execute]
    change readBlock _ _ _ _ (doneRank u.1)=_
    rw [hs,doneRank]
  · intro l hl
    have hmem:l∈u.2.map Query.label := (htr.2.1 l).mpr ⟨hl,by simp⟩
    obtain ⟨q,hq,hql⟩ := List.mem_map.mp hmem
    have ht:trace (aliceTree π bs n x) a=u.2 := by
      rw [aliceTree,scriptTree_trace,fixed_execute]
    have hqin:q∈trace (aliceTree π bs n x) a := by rwa [ht]
    have hn:((trace (aliceTree π bs n x) a).map Query.label).Nodup := by rw [ht];exact htr.1
    rw [←hql,trace_input _ _ hn _ hqin,(htr.2.2 q hq).2]
  · intro y
    obtain ⟨j',f',hs',hj',hpre',htr',hpair⟩ := raw_pair_word n keep x y a u.1 u.2
      ⟨j,f,hs,hj,hpre,htr,hm⟩
    rw [hs] at hs'
    have he:j=j'∧f=f' := by cases hs';exact ⟨rfl,rfl⟩
    rcases he with ⟨he1,he2⟩
    subst j' f'
    apply tapeAt_rank _ hpair

#print axioms aliceTree_wf
#print axioms alice_tree_exact
end FixedPermutation
