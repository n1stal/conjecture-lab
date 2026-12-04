module
public import FixedScript
public import CycleNecessity

@[expose] public section
noncomputable section
namespace FixedPermutation
open FiniteQuantumNoUnit OptimalModPR
open Equiv
open scoped BigOperators
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

/-- Bob queries every supplied PR label in ascending order, always
with his external input bit y, and reads the complete local tape. -/
def collect {C:Type}(start:ℕ)(y:Bool)(m:ℕ)(read:(Fin m → Bool) → C):BTree C  := 
  match m with
  | 0 => .leaf (read (fun j => Fin.elim0 j))
  | m+1 => .query start y (fun b => collect (start+1) y m (fun r => read (Fin.cons b r)))

lemma collect_output {C:Type}(start:ℕ)(y:Bool)(m:ℕ)
    (read:(Fin m → Bool) → C)(a:Tape):
    output (collect start y m read) a=read (fun j => a (start+j.val))  :=  by
  induction m generalizing start with
  | zero => 
    simp only [collect,output]
    congr 1
    funext j
    exact Fin.elim0 j
  | succ m ih => 
    simp only [collect,output,ih]
    congr 1
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · simp only [Fin.cons_succ,Fin.val_succ]
      congr 1
      omega

lemma collect_wf {C:Type}(start:ℕ)(y:Bool)(m:ℕ)(read:(Fin m → Bool) → C)
    (R:Finset ℕ)(h:∀ i,start ≤ i → i < start+m → i∈R):
    WF R (collect start y m read)  :=  by
  induction m generalizing start R with
  | zero => trivial
  | succ m ih => 
    refine ⟨h start le_rfl (by omega),fun b => ?_⟩
    apply ih
    intro i hi ht
    exact Finset.mem_erase.mpr ⟨by omega,h i (by omega) (by omega)⟩

lemma collect_inputs {C:Type}(start:ℕ)(y:Bool)(m:ℕ)(read:(Fin m → Bool) → C)
    (a:Tape)(i:ℕ)(hlo:start ≤ i)(hhi:i < start+m):
    inputs (collect start y m read) a i=y  :=  by
  induction m generalizing start with
  | zero => omega
  | succ m ih => 
    by_cases he:i=start
    · subst i
      simp [collect,inputs]
    · simp only [collect,inputs,Function.update_of_ne he]
      exact ih (start+1) _ (by omega) (by omega)

variable {C:Type}[Fintype C][Nonempty C][DecidableEq C]

def bobRead (π:Perm C)(bs:List (Orbit π))(n:ℕ)(y:Bool)(a:Fin n → Bool):C  := 
  let i := (tapeEquiv n).symm a
  let j := if y then keptMate n (blockKeep (orbLen π) bs) false i.val else i.val
  readBlock (orbLen π) (orbRead π) bs 0 j

def fixedProtocol (π:Perm C)(bs:List (Orbit π))(n:ℕ):RawProtocol n C where
  alice := aliceTree π bs n
  bob y := collect 0 y n (bobRead π bs n y)
  alice_wf := aliceTree_wf π bs n
  bob_wf y := collect_wf 0 y n _ _ (by intro i hi ht;exact Finset.mem_range.mpr (by omega))

lemma fixed_alice_on_rank (π:Perm C)(bs:List (Orbit π))(n:ℕ)(x:Bool)(i:Fin (2^n)):
    rawA (fixedProtocol π bs n) x (tapeAt n i)=
      readBlock (orbLen π) (orbRead π) bs 0 i.val  :=  by
  obtain ⟨j,f,hj,ha,hinputs,hpair⟩ := alice_tree_exact π bs n x (extend (tapeAt n i))
  rw [restrict_extend] at hj
  have he:j=i := tapeAt_inj n hj
  subst j
  exact ha

lemma fixed_bob_read (π:Perm C)(bs:List (Orbit π))(n:ℕ)(y:Bool)(a:Fin n → Bool):
    rawB (fixedProtocol π bs n) y a=bobRead π bs n y a  :=  by
  change output (collect 0 y n _) (extend a)=_
  rw [collect_output]
  congr 1
  funext j
  simp [extend,j.isLt]

lemma fixed_raw_pair (π:Perm C)(bs:List (Orbit π))(n:ℕ)(x y:Bool)(a:Fin n → Bool):
    ∃ i:Fin (2^n),tapeAt n i=a ∧
      rawPair (fixedProtocol π bs n) x y a =
        tapeAt n ⟨if y then keptMate n (blockKeep (orbLen π) bs) x i.val else i.val,
          by split_ifs;exact keptMate_lt i.isLt _ _;exact i.isLt⟩  :=  by
  obtain ⟨i,f,hi,ha,hinputs,hpair⟩ := alice_tree_exact π bs n x (extend a)
  rw [restrict_extend] at hi
  refine ⟨i,hi,?_⟩
  rw [hpair y]
  funext j
  change forwardRaw (fixedProtocol π bs n) x y (extend a) j.val =
     pairedTape (extend a) f y j.val
  rw [forwardRaw_relation]
  have hb:inputs ((fixedProtocol π bs n).bob y)
      (forwardRaw (fixedProtocol π bs n) x y (extend a)) j.val=y := 
    collect_inputs 0 y n _ _ _ (by omega) (by simpa using j.isLt)
  rw [hb]
  change shifted (extend a j.val) (inputs (aliceTree π bs n x) (extend a) j.val) y=_
  rw [hinputs j.val j.isLt]
  rfl

/-- The fixed finite raw protocol matches the normalized support of
the ORIGINAL permutation table: the three zero-input cells agree,
and the 11 cell applies the original cycle permutation. -/
theorem fixed_support (π:Perm C)(bs:List (Orbit π))(n:ℕ)
    (hsize:blockSize (orbLen π) bs=2^n):
    supportPerfect π (fixedProtocol π bs n)  :=  by
  intro x y a
  rcases fixed_raw_pair π bs n x y a with ⟨i,hi,hpair⟩
  rw [←hi] at hpair ⊢
  rw [fixed_alice_on_rank]
  -- Retain the actual raw paired tape, then use Bob's local rank decoder.
  rw [fixed_bob_read]
  rw [hpair]
  unfold bobRead
  have he (j:Fin (2^n)):(tapeEquiv n).symm (tapeAt n j)=j := 
    (tapeEquiv n).symm_apply_apply j
  rw [he]
  cases x <;> cases y
  · simp [normalized]
  · simp only [Bool.false_eq_true,ite_false,ite_true,normalized,Bool.false_and,Perm.one_apply]
    rw [keptMate_inv i.isLt]
  · simp [normalized]
  · simp only [ite_true,normalized,Bool.true_and,Perm.coe_one,id_eq]
    rw [←blockMate_fixed hsize true,←blockMate_fixed hsize false]
    apply block_read_cycle _ _ _ (orbRead_cycle π)
    simpa [hsize] using i.isLt

/-- Full raw joint law, not just a support graph. On each original
output label the count is exactly the number of blocks of its cycle. -/
theorem fixed_cell_count (π:Perm C)(bs:List (Orbit π))(n:ℕ)
    (hsize:blockSize (orbLen π) bs=2^n)(x y:Bool)(a b:C):
    rawCell (fixedProtocol π bs n) x y a b=
      if b=normalized π x y a then (bs.count (orbitOf π a):ℝ)/(2:ℝ)^n else 0  :=  by
  let P := fixedProtocol π bs n
  have hs:supportPerfect π P := fixed_support π bs n hsize
  have hc:(∑ t:Fin n → Bool,if rawA P x t=a then (1:ℕ) else 0)=
      bs.count (orbitOf π a) := by
    calc
      _ = ∑ i:Fin (2^n),if readBlock (orbLen π) (orbRead π) bs 0 i.val=a then (1:ℕ) else 0  :=  by
        symm
        apply Fintype.sum_equiv (tapeEquiv n) _ _
        intro i
        rw [show rawA P x ((tapeEquiv n) i)=_ from fixed_alice_on_rank π bs n x i]
      _ = _  :=  by
        rw [←hsize]
        exact count_block_read π bs 0 a
  unfold rawCell
  change (∑ t:Fin n → Bool,if rawA P x t=a∧rawB P y (rawPair P x y t)=b then (1:ℝ) else 0)/_ = _
  by_cases hb:b=normalized π x y a
  · rw [ite_eq_left hb]
    have he:(∑ t:Fin n → Bool,if rawA P x t=a∧rawB P y (rawPair P x y t)=b then (1:ℝ) else 0)=
      ∑ t:Fin n → Bool,if rawA P x t=a then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [hs x y t,hb]
      simp [Equiv.apply_eq_iff_eq]
    rw [he]
    have hh:((∑ t:Fin n → Bool,if rawA P x t=a then (1:ℕ) else 0):ℝ)=
        (bs.count (orbitOf π a):ℝ) := by exact_mod_cast hc
    push_cast at hh
    simpa using congrArg (fun r:ℝ => r/(2:ℝ)^n) hh
  · rw [ite_eq_right hb]
    have he:(∑ t:Fin n → Bool,if rawA P x t=a∧rawB P y (rawPair P x y t)=b then (1:ℝ) else 0)=0 := by
      apply Finset.sum_eq_zero
      intro t ht
      rw [hs x y t]
      by_cases ha:rawA P x t=a
      · simp [ha,Ne.symm hb]
      · simp [ha]
    rw [he,zero_div]

#print axioms fixed_support
#print axioms fixed_cell_count
end FixedPermutation
