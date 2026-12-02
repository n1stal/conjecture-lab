module

public import ThinProjection
public import PancakeFiveRoots
public import FiveBetaUpper

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators
open Finset
noncomputable section
variable {n m:ℕ}

def chargeCount5 (r:Fin n→ZMod 5) (z:ZMod 5):ℕ:=
  (univ.filter (fun i=>r i=z)).card
def nzCount5 (r:Fin n→ZMod 5):ℕ:=(univ.filter (fun i=>r i≠0)).card
def patternList (a b c d:ℕ):List (Fin 5):=
  List.replicate a 1 ++ List.replicate b 2 ++ List.replicate c 3 ++ List.replicate d 4
def fivePattern (r:Fin n→ZMod 5):List (Fin 5):=
  patternList (chargeCount5 r 1) (chargeCount5 r 2) (chargeCount5 r 3) (chargeCount5 r 4)

theorem root5_upper (z:ZMod 5):|(root z).re|≤(weightA z.val:ℝ)/100000000:=by
  have h:∀z:ZMod 5,z=0∨z=1∨z=2∨z=3∨z=4:=by decide
  have ha:0<a5:=by linarith[a5_bounds.1]
  have hb:0<b5:=by linarith[b5_eq]
  rcases h z with h0|h1|h2|h3|h4
  · subst z; norm_num[root_zero,weightA]
  · subst z; rw[root5_one_re,abs_of_pos ha]; change a5≤30901700/100000000; linarith[a5_bounds.2]
  · subst z; rw[root5_two_re,abs_neg,abs_of_pos hb]; change b5≤80901700/100000000; linarith[a5_bounds.2,b5_eq]
  · subst z; rw[root5_three_re,abs_neg,abs_of_pos hb]; change b5≤80901700/100000000; linarith[a5_bounds.2,b5_eq]
  · subst z; rw[root5_four_re,abs_of_pos ha]; change a5≤30901700/100000000; linarith[a5_bounds.2]

theorem selectedLabels_card (s:Fin n→Bool) (p:Perm n):
    (selectedLabels s p).length=(univ.filter fun i:Fin n=>s i).card:=by
  have hN:(orderLabels p).Nodup:=by
    unfold orderLabels orderWord
    exact List.nodup_ofFn_ofInjective p.symm.injective
  have hn:(selectedLabels s p).Nodup:=hN.filter _
  rw[←List.toFinset_card_of_nodup hn]
  congr 1
  ext i
  simp [selectedLabels,orderLabels,orderWord,List.mem_ofFn]
  intro _
  exact ⟨p i,by simp⟩

@[simp] theorem charDigit_zero (r:Fin n→ZMod 5) (i:Fin n):charDigit r i=0↔r i=0:=by
  constructor
  · intro h
    apply ZMod.val_injective 5
    exact congrArg Fin.val h
  · intro h
    simp[charDigit,h]

theorem charDigit_valEq (r:Fin n→ZMod 5) (i:Fin n) (d:Fin 5):
    charDigit r i=d↔r i=(d.val:ZMod 5):=by
  constructor
  · intro h
    apply ZMod.val_injective 5
    have he:=congrArg Fin.val h
    simp [charDigit,ZMod.val_natCast,Nat.mod_eq_of_lt d.isLt] at he ⊢
    exact he
  · intro h
    apply Fin.ext
    simp[charDigit,h,ZMod.val_natCast,Nat.mod_eq_of_lt d.isLt]

theorem count5_partition (r:Fin n→ZMod 5):
    nzCount5 r=chargeCount5 r 1+chargeCount5 r 2+chargeCount5 r 3+chargeCount5 r 4:=by
  let C (z:ZMod 5):Finset (Fin n):=univ.filter (fun i=>r i=z)
  have hDis (z w:ZMod 5) (hn:z≠w):Disjoint (C z) (C w):=by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp [C] at hi hj
    exact hn (hi.symm.trans hj)
  have hU : univ.filter (fun i:Fin n=>r i≠0)=C 1∪C 2∪C 3∪C 4:=by
    ext i
    simp [C]
    have H:∀z:ZMod 5,z=0∨z=1∨z=2∨z=3∨z=4:=by decide
    rcases H (r i) with h|h|h|h|h <;> simp[h] <;> decide
  unfold nzCount5 chargeCount5
  rw[hU,card_union_of_disjoint,card_union_of_disjoint,card_union_of_disjoint]
  · exact hDis 1 2 (by decide)
  · rw[disjoint_union_left]
    exact ⟨hDis 1 3 (by decide),hDis 2 3 (by decide)⟩
  · rw[disjoint_union_left,disjoint_union_left]
    exact ⟨⟨hDis 1 4 (by decide),hDis 2 4 (by decide)⟩,hDis 3 4 (by decide)⟩

theorem pattern_length (r:Fin n→ZMod 5):(fivePattern r).length=nzCount5 r:=by
  simp[fivePattern,patternList,count5_partition,Nat.add_assoc]

theorem exists_keep (r:Fin n→ZMod 5) (hq:nzCount5 r≤m) (hm:m≤n):
    ∃ S:Finset (Fin n),S.card=m∧(∀i,r i≠0→i∈S):=by
  classical
  let A:Finset (Fin n):=univ.filter (fun i=>r i≠0)
  have hC:A.card=nzCount5 r:=rfl
  have hcompl:Aᶜ.card=n-A.card:=by simp [Finset.card_compl]
  obtain ⟨B,hB,hbc⟩:=exists_subset_card_eq (s:=Aᶜ) (n:=m-A.card) (by omega)
  have hD:Disjoint A B:=disjoint_of_subset_right hB disjoint_compl_right
  refine ⟨A∪B,?_,?_⟩
  · rw[card_union_of_disjoint hD,hbc];omega
  · intro i hi
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hi⟩)

theorem selectedLabel_count (r:Fin n→ZMod 5) (S:Finset (Fin n)) (hS:S.card=m)
    (p:Perm n) (z:Fin 5):
    (thinWord m (fun i=>decide (i∈S)) r p).count z=(S.filter (fun i=>charDigit r i=z)).card:=by
  classical
  have he:(selectedLabels (fun i=>decide (i∈S)) p).length=m:=by
    rw[selectedLabels_card]
    simpa using hS
  rw[thinWord,List.take_of_length_le he.le,List.count_eq_length_filter,List.filter_map,List.length_map]
  unfold selectedLabels
  rw[List.filter_filter]
  have he2:=selectedLabels_card (fun i=>(charDigit r i == z) && decide (i∈S)) p
  unfold selectedLabels at he2
  change ((orderLabels p).filter (fun i=>(charDigit r i == z) && decide (i∈S))).length = _
  rw[he2]
  congr 1
  ext i
  simp [and_comm]

theorem fixed_thin_perm (r:Fin n→ZMod 5) (S:Finset (Fin n)) (hS:S.card=m)
    (hkeep:∀i,r i≠0→i∈S) (p:Perm n):
    (thinWord m (fun i=>decide (i∈S)) r p).Perm
      (List.replicate (m-nzCount5 r) 0++fivePattern r):=by
  classical
  apply List.perm_iff_count.mpr
  intro z
  rw[selectedLabel_count r S hS p z]
  have hc (d:Fin 5) (hd:d≠0): (S.filter (fun i=>charDigit r i=d))=
      univ.filter (fun i=>r i=(d.val:ZMod 5)):=by
    ext i
    simp only[mem_filter,mem_univ,true_and,charDigit_valEq]
    constructor
    · exact fun h=>h.2
    · intro h
      refine ⟨hkeep i ?_,h⟩
      intro h0
      exact hd ((charDigit_zero r i).mpr h0 ▸ (charDigit_valEq r i d).mpr h).symm
  have h0:(S.filter (fun i=>charDigit r i=(0:Fin 5))).card=m-nzCount5 r:=by
    simp_rw[charDigit_zero]
    have hn:(S.filter (fun i=>r i≠0))=univ.filter (fun i=>r i≠0):=by ext i;simp;tauto
    have hU:(S.filter (fun i=>r i=0))∪(S.filter (fun i=>r i≠0))=S:=by ext i;simp;tauto
    have hD:Disjoint (S.filter (fun i=>r i=0)) (S.filter (fun i=>r i≠0)):=by
      rw[Finset.disjoint_left]
      intro i hi hj
      exact (mem_filter.mp hj).2 (mem_filter.mp hi).2
    have hh:=congrArg Finset.card hU
    rw[card_union_of_disjoint hD,hS,hn] at hh
    unfold nzCount5
    omega
  have hz:∀z:Fin 5,z=0∨z=1∨z=2∨z=3∨z=4:=by decide
  rcases hz z with hz|hz|hz|hz|hz
  · subst z
    rw[h0]
    simp [fivePattern,patternList,List.count_append,List.count_replicate]
  all_goals
    subst z
    rw[hc _ (by decide)]
    norm_num [fivePattern,patternList,chargeCount5,List.count_append,List.count_replicate]

theorem fixed_thin_bound (r:Fin n→ZMod 5) (m t:ℕ)
    (hq:nzCount5 r≤m) (hm:m≤n) (ht:t≤m*100000000)
    (val:List (Fin 5)→ℕ)
    (hcheck:∀w:List (Fin 5), w.length=m→w.Perm (List.replicate (m-nzCount5 r) 0++fivePattern r)→
      0<val w ∧ ((List.range m).map fun k=>weightA (prefixA (k+1) w)*val (flipA (k+1) w)).sum ≤(m*100000000-t)*val w)
    (u:Perm n→ℝ):
    ((t:ℝ)/100000000)*absPosNorm u≤absPosEnergy r u:=by
  obtain ⟨S,hS,hkeep⟩:=exists_keep r hq hm
  let sel:Fin n→Bool:=fun i=>decide (i∈S)
  have hf:fullEnough sel m:=by
    unfold fullEnough
    rw[selectedLabels_card]
    simp[sel,hS]
  apply thin_bound sel r hf _ t ht val _ root5_upper u
  · intro i hi
    by_contra hn
    have hh:=hkeep i hn
    simp [sel,hh] at hi
  · intro p
    exact hcheck _ (thinWord_length sel r hf p) (fixed_thin_perm r S hS hkeep p)

theorem many_thin_bound (r:Fin n→ZMod 5) (hq:5≤nzCount5 r) (t:ℕ) (ht:t≤500000000)
    (val:List (Fin 5)→ℕ)
    (hcheck:∀w:List (Fin 5),w.length=5→(∀d∈w,d≠0)→
       0<val w ∧ ((List.range 5).map fun k=>weightA (prefixA (k+1) w)*val (flipA (k+1) w)).sum ≤(500000000-t)*val w)
    (u:Perm n→ℝ):
    ((t:ℝ)/100000000)*absPosNorm u≤absPosEnergy r u:=by
  let sel:Fin n→Bool:=fun i=>decide (r i≠0)
  have hf:fullEnough sel 5:=by
    unfold fullEnough
    rw[selectedLabels_card]
    simpa [sel,nzCount5] using hq
  apply thin_bound sel r hf _ t ht val _ root5_upper u
  · intro i hi
    simpa [sel] using hi
  · intro p
    apply hcheck _ (thinWord_length sel r hf p)
    intro d hd
    unfold thinWord at hd
    obtain ⟨i,hi,he⟩:=List.mem_map.mp hd
    subst d
    have hmem:=List.mem_of_mem_take hi
    have hn:(r i)≠0:=by
      unfold selectedLabels at hmem
      simpa [List.mem_filter,sel] using (List.mem_filter.mp hmem).2
    exact fun hz=>hn ((charDigit_zero r i).mp hz)

#print axioms fixed_thin_bound
#print axioms many_thin_bound
end
end Pancake
