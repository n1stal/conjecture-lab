module

public import AbsWords
public import WordTrie
public import Mathlib.Data.List.FinRange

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
variable {n:ℕ}

def canonWord (r:Fin n→ZMod 5):List (Fin 5) :=
  List.ofFn fun i:Fin n=>⟨(r i).val,ZMod.val_lt _⟩

theorem absWord_perm (r:Fin n→ZMod 5) (p:Perm n) : (absWord r p).Perm (canonWord r) := by
  exact Equiv.Perm.ofFn_comp_perm p.symm (fun i:Fin n=>(⟨(r i).val,ZMod.val_lt _⟩:Fin 5))

@[simp] theorem absWord_length (r:Fin n→ZMod 5) (p:Perm n): (absWord r p).length=n:=by simp[absWord]

theorem symm_posFlip_apply (p:Perm n) (k i:Fin n) : (posFlip k p).symm i=p.symm (reverseAt k i) := by
  apply (posFlip k p).injective
  rw [Equiv.apply_symm_apply,posFlip_apply,Equiv.apply_symm_apply,reverseAt_involutive]

def orderWord {α:Type*} (f:Fin n→α) (p:Perm n):List α :=
  List.ofFn fun i=>f (p.symm i)

theorem orderWord_flip {α:Type*} (f:Fin n→α) (p:Perm n) (k:Fin n) :
    orderWord f (posFlip k p)=( (orderWord f p).take (k.val+1)).reverse ++ (orderWord f p).drop (k.val+1) := by
  unfold orderWord
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hin:i<n:=by simpa using hi
    have hlen:((List.ofFn fun i=>f (p.symm i)).take (k.val+1)).reverse.length=k.val+1:=by simp
    by_cases hik:i≤k.val
    · rw [List.getElem_append_left (by omega :i<((List.ofFn fun i=>f (p.symm i)).take (k.val+1)).reverse.length)]
      rw [List.getElem_reverse,List.getElem_take,List.getElem_ofFn,List.getElem_ofFn,symm_posFlip_apply]
      apply congrArg (fun a=>f (p.symm a))
      apply Fin.ext
      rw [reverseAt_val_le _ _ hik]
      simp
    · rw [List.getElem_append_right (by omega :((List.ofFn fun i=>f (p.symm i)).take (k.val+1)).reverse.length ≤ i)]
      rw [List.getElem_drop,List.getElem_ofFn,List.getElem_ofFn,symm_posFlip_apply]
      apply congrArg (fun a=>f (p.symm a))
      apply Fin.ext
      rw [reverseAt_val_gt k ⟨i,hin⟩ (Nat.lt_of_not_ge hik)]
      simp [hlen]
      omega

theorem absWord_flip (r:Fin n→ZMod 5) (p:Perm n) (k:Fin n) :
    absWord r (posFlip k p)=flipA (k.val+1) (absWord r p) :=
  orderWord_flip (fun i=> (⟨(r i).val,ZMod.val_lt _⟩:Fin 5)) p k

theorem range_ofFn_val (n:ℕ):List.range n=List.ofFn (fun i:Fin n=>i.val):=by
  apply List.ext_getElem
  · simp
  · intros
    simp

theorem sum_take_ofFn {α:Type*} [AddCommMonoid α] (f:Fin n→α) (k:ℕ) (hk:k≤n) :
    ((List.ofFn f).take k).sum=∑ i:Fin n,if i.val<k then f i else 0 := by
  have hL:(List.ofFn f).take k=List.ofFn (fun i:Fin k=>f ⟨i.val,lt_of_lt_of_le i.isLt hk⟩):=by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hk]
    · intro i hi hj
      simp
  rw [hL,List.sum_ofFn,←sum_filter]
  apply sum_bij (fun i _=> ⟨i.val,lt_of_lt_of_le i.isLt hk⟩)
  · intro i hi
    simp
  · intro i hi j hj he
    exact Fin.ext (congrArg (fun x:Fin n=>x.val) he)
  · intro i hi
    have hik:i.val<k:=(mem_filter.mp hi).2
    exact ⟨⟨i.val,hik⟩,mem_univ _,rfl⟩
  · intros
    rfl

theorem prefixA_charge (r:Fin n→ZMod 5) (p:Perm n) (k:Fin n):
    prefixA (k.val+1) (absWord r p)=(chargeSum r p k).val := by
  unfold prefixA absWord
  rw [List.map_take,List.map_ofFn]
  rw [sum_take_ofFn _ _ (by omega)]
  have hcast : ((∑ i:Fin n,if i.val<k.val+1 then (r (p.symm i)).val else 0):ℕ) =
      ∑ i:Fin n,if (p i).val≤k.val then (r i).val else 0 := by
    rw [←Equiv.sum_comp p]
    simp
  simp only [Function.comp_apply]
  rw [hcast]
  have he : (((∑ i:Fin n,if (p i).val≤k.val then (r i).val else 0):ℕ):ZMod 5)=chargeSum r p k := by
    unfold chargeSum
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    split_ifs <;> simp
  rw [←he,ZMod.val_natCast]

theorem absWord_bound (r:Fin n→ZMod 5) (t:ℕ) (ht:t≤n*100000000) (todo:List (Fin 5))
    (root:WordTrie) (hp:(canonWord r).Perm todo)
    (h:verifyTrie n t todo root=true)
    (hUp:∀ z:ZMod 5, |(Pancake.root z).re|≤(weightA z.val:ℝ)/100000000)
    (u:Perm n→ℝ) :
    ((t:ℝ)/100000000)*absPosNorm u≤absPosEnergy r u := by
  let V:Perm n→ℝ:=fun p=>root.lookup (absWord r p)
  have hcheck (p:Perm n) :=verifyTrie_correct n t todo root (absWord r p)
    (absWord_length r p) ((absWord_perm r p).trans hp) h
  have hV:∀p,0<V p:=by intro p; change 0<((root.lookup (absWord r p):ℕ):ℝ); exact_mod_cast (hcheck p).1
  have hrow : ∀p:Perm n, ∑ k:Fin n, |weight r p k| * V (posFlip k p) ≤
      ((n:ℝ)-(t:ℝ)/100000000)*V p := by
    intro p
    have hh := (hcheck p).2
    have he : ((List.range n).map fun k=>weightA (prefixA (k+1) (absWord r p))*root.lookup (flipA (k+1) (absWord r p))).sum =
        ∑ k:Fin n,weightA (chargeSum r p k).val*root.lookup (absWord r (posFlip k p)) := by
      rw [range_ofFn_val,List.map_ofFn,List.sum_ofFn]
      apply sum_congr rfl
      intro k _
      simp only [Function.comp_apply]
      rw [prefixA_charge,absWord_flip]
    rw [he] at hh
    have hc : (∑ k:Fin n,((weightA (chargeSum r p k).val:ℕ):ℝ)*V (posFlip k p)) ≤
        ((n:ℝ)*100000000-(t:ℝ))*V p := by
      have hreal:((∑ k:Fin n,weightA (chargeSum r p k).val*root.lookup (absWord r (posFlip k p)):ℕ):ℝ) ≤
          ((n*100000000-t:ℕ):ℝ)*V p := by dsimp [V]; exact_mod_cast hh
      push_cast [Nat.cast_sub ht] at hreal
      exact hreal
    calc
      _ ≤ ∑ k:Fin n,((weightA (chargeSum r p k).val:ℕ):ℝ)/100000000*V (posFlip k p) := by
        exact sum_le_sum (fun k _=>mul_le_mul_of_nonneg_right (hUp _) (hV _).le)
      _ = (∑ k:Fin n,((weightA (chargeSum r p k).val:ℕ):ℝ)*V (posFlip k p))/100000000:=by
        rw [sum_div];apply sum_congr rfl;intros;ring
      _ ≤ _ :=by apply (div_le_iff₀ (by norm_num:(0:ℝ)<100000000)).mpr; linarith [hc]
  have hb:=ground_state posFlip posFlip_involutive (fun p k=>|weight r p k|) (fun _ _=>abs_nonneg _)
    (fun p k=>by rw[weight_flip]) V hV ((t:ℝ)/100000000)
    (by simpa using hrow) u
  exact hb
#print axioms absWord_bound
end
end Pancake
