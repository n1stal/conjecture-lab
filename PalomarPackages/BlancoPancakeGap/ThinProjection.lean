module

public import WordBridge
public import ThinCut
public import ThinEnergy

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
def orderLabels (p:Perm n):List (Fin n):=orderWord id p
def selectedLabels (s:Fin n→Bool) (p:Perm n):List (Fin n):=(orderLabels p).filter s
def charDigit (r:Fin n→ZMod 5) (i:Fin n):Fin 5:=⟨(r i).val,ZMod.val_lt _⟩
def thinWord (m:ℕ) (s:Fin n→Bool) (r:Fin n→ZMod 5) (p:Perm n):List (Fin 5):=
  ((selectedLabels s p).take m).map (charDigit r)

@[simp] theorem orderLabels_length (p:Perm n):(orderLabels p).length=n:=by simp[orderLabels,orderWord]

theorem orderLabels_perm (p:Perm n): (orderLabels p).Perm (List.ofFn (fun i:Fin n=>i)):=by
  exact Equiv.Perm.ofFn_comp_perm p.symm id

theorem selectedLabels_perm (s:Fin n→Bool) (p q:Perm n):(selectedLabels s p).Perm (selectedLabels s q):=by
  exact ((orderLabels_perm p).trans (orderLabels_perm q).symm).filter s

theorem selectedLabels_length_eq (s:Fin n→Bool) (p q:Perm n):
    (selectedLabels s p).length=(selectedLabels s q).length:=
  (selectedLabels_perm s p q).length_eq

def fullEnough (s:Fin n→Bool) (m:ℕ):Prop:=m≤(selectedLabels s (Equiv.refl (Fin n))).length

theorem enough_all (s:Fin n→Bool) (h:fullEnough s m) (p:Perm n):m≤(selectedLabels s p).length:=by
  rw[selectedLabels_length_eq s p (Equiv.refl (Fin n))]
  exact h

theorem thinWord_length (s:Fin n→Bool) (r:Fin n→ZMod 5) (h:fullEnough s m) (p:Perm n):
    (thinWord m s r p).length=m:=by
  simp[thinWord,Nat.min_eq_left (enough_all s h p)]

def cutAt (s:Fin n→Bool) (h:fullEnough s m) (p:Perm n) (j:Fin m):Fin n :=
  ⟨cutLen s (j.val+1) (orderLabels p)-1,by
    have h0:0<cutLen s (j.val+1) (orderLabels p):=
      cutLen_pos s _ _ (by omega) (le_trans (by omega :j.val+1≤m) (enough_all s h p))
    have hn:=cutLen_le s (j.val+1) (orderLabels p)
    rw[orderLabels_length] at hn
    omega⟩

theorem cutAt_length (s:Fin n→Bool) (h:fullEnough s m) (p:Perm n) (j:Fin m):
    (cutAt s h p j).val+1=cutLen s (j.val+1) (orderLabels p):=by
  have hp:=cutLen_pos s (j.val+1) (orderLabels p)
    (by omega) (le_trans (by omega:j.val+1≤m) (enough_all s h p))
  unfold cutAt
  simp
  omega

theorem cutAt_inj (s:Fin n→Bool) (h:fullEnough s m) (p:Perm n):
    Function.Injective (cutAt s h p):=by
  intro i j he
  have hc:cutLen s (i.val+1) (orderLabels p)=cutLen s (j.val+1) (orderLabels p):=by
    rw[←cutAt_length s h p i,←cutAt_length s h p j,he]
  have hh:=cutLen_inj s (orderLabels p)
    (le_trans (by omega :i.val+1≤m) (enough_all s h p))
    (le_trans (by omega :j.val+1≤m) (enough_all s h p)) hc
  exact Fin.ext (by omega)

theorem orderLabels_flip (p:Perm n) (k:Fin n):orderLabels (posFlip k p)=flipL (k.val+1) (orderLabels p):=
  orderWord_flip id p k

theorem cutAt_invariant (s:Fin n→Bool) (h:fullEnough s m) (p:Perm n) (j:Fin m):
    cutAt s h (posFlip (cutAt s h p j) p) j=cutAt s h p j:=by
  apply Fin.ext
  have hh := cutAt_length s h (posFlip (cutAt s h p j) p) j
  rw[orderLabels_flip,cutAt_length s h p j,cutLen_invariant s (j.val+1) (orderLabels p)
    (le_trans (by omega:j.val+1≤m) (enough_all s h p))] at hh
  have hr:=cutAt_length s h p j
  omega

theorem thinWord_flip (s:Fin n→Bool) (r:Fin n→ZMod 5) (h:fullEnough s m) (p:Perm n) (j:Fin m):
    thinWord m s r (posFlip (cutAt s h p j) p)=flipA (j.val+1) (thinWord m s r p):=by
  unfold thinWord selectedLabels
  rw[orderLabels_flip,cutAt_length,filter_flipL s (j.val+1) (orderLabels p)
    (le_trans (by omega:j.val+1≤m) (enough_all s h p))]
  rw[take_flipL (j.val+1) m _ (by omega)]
  simp[flipL,flipA,List.map_append,List.map_reverse,List.map_take,List.map_drop]

theorem map_sum_filter_zero (s:Fin n→Bool) (f:Fin n→ℕ) (hf:∀i,s i=false→f i=0)
    (l:List (Fin n)): (l.map f).sum=((l.filter s).map f).sum:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    by_cases ha:s a=true
    · simp[ha,ih]
    · have hf' : s a=false:=Bool.eq_false_of_not_eq_true ha
      simp[ha,ih,hf a hf']

theorem absWord_map (r:Fin n→ZMod 5) (p:Perm n):
    absWord r p=(orderLabels p).map (charDigit r):=by
  simp only[orderLabels,orderWord,List.map_ofFn,absWord]
  rfl

theorem thinWord_charge (s:Fin n→Bool) (r:Fin n→ZMod 5) (h:fullEnough s m)
    (hzero:∀i,s i=false → r i = 0) (p:Perm n) (j:Fin m):
    prefixA (j.val+1) (thinWord m s r p)=(chargeSum r p (cutAt s h p j)).val:=by
  rw[←prefixA_charge,cutAt_length,absWord_map]
  unfold prefixA thinWord selectedLabels
  simp only[←List.map_take,List.map_map,List.take_take,Nat.min_eq_left (by omega:j.val+1≤m)]
  have he:=map_sum_filter_zero s (Fin.val ∘ charDigit r)
    (fun i hi=>by simp[charDigit,hzero i hi]) ((orderLabels p).take (cutLen s (j.val+1) (orderLabels p)))
  rw[he,cutLen_take_filter]

/-- A certificate at compressed word length m lower-bounds the whole actual absolute sector. -/
theorem thin_bound (s:Fin n→Bool) (r:Fin n→ZMod 5) (h:fullEnough s m)
    (hzero:∀i,s i=false → r i = 0) (t:ℕ) (ht:t≤m*100000000) (val:List (Fin 5)→ℕ)
    (hcheck:∀p:Perm n,0<val (thinWord m s r p) ∧
      ((List.range m).map fun k=>weightA (prefixA (k+1) (thinWord m s r p))*val (flipA (k+1) (thinWord m s r p))).sum
        ≤(m*100000000-t)*val (thinWord m s r p))
    (hUp:∀z:ZMod 5,|(Pancake.root z).re|≤(weightA z.val:ℝ)/100000000)
    (u:Perm n→ℝ):
    ((t:ℝ)/100000000)*absPosNorm u≤absPosEnergy r u:=by
  let T:Fin m→Perm n→Perm n:=fun j p=>posFlip (cutAt s h p j) p
  have hinv:∀j,Function.Involutive (T j):=by
    intro j p
    unfold T
    rw[cutAt_invariant,posFlip_involutive]
  let c:Perm n→Fin m→ℝ:=fun p j=>|weight r p (cutAt s h p j)|
  have hsym:∀p j,c (T j p) j=c p j:=by
    intro p j
    unfold c T
    rw[cutAt_invariant,weight_flip]
  let V:Perm n→ℝ:=fun p=>val (thinWord m s r p)
  have hV:∀p,0<V p:=by
    intro p
    change 0<((val (thinWord m s r p):ℕ):ℝ)
    exact_mod_cast (hcheck p).1
  have hrow : ∀p:Perm n,∑ j:Fin m,c p j * V (T j p) ≤ ((m:ℝ)-(t:ℝ)/100000000)*V p:=by
    intro p
    have hh:=(hcheck p).2
    have he:((List.range m).map fun k=>weightA (prefixA (k+1) (thinWord m s r p))*val (flipA (k+1) (thinWord m s r p))).sum
      =∑j:Fin m,weightA (chargeSum r p (cutAt s h p j)).val*val (thinWord m s r (T j p)):=by
      rw[range_ofFn_val,List.map_ofFn,List.sum_ofFn]
      apply sum_congr rfl
      intro j _
      simp only[Function.comp_apply,T]
      rw[thinWord_charge s r h hzero,thinWord_flip]
    rw[he] at hh
    have hc:(∑ j:Fin m,(weightA (chargeSum r p (cutAt s h p j)).val:ℝ)*V (T j p))
      ≤((m:ℝ)*100000000-(t:ℝ))*V p:=by
      have hp:((∑j:Fin m,weightA (chargeSum r p (cutAt s h p j)).val*val (thinWord m s r (T j p)):ℕ):ℝ)
        ≤((m*100000000-t:ℕ):ℝ)*V p:=by dsimp[V]; exact_mod_cast hh
      push_cast [Nat.cast_sub ht] at hp
      exact hp
    calc
      _≤∑ j:Fin m,(weightA (chargeSum r p (cutAt s h p j)).val:ℝ)/100000000*V (T j p):=
        sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right (hUp _) (hV _).le)
      _=(∑ j:Fin m,(weightA (chargeSum r p (cutAt s h p j)).val:ℝ)*V (T j p))/100000000:=by
        rw[sum_div];apply sum_congr rfl;intros;ring
      _≤_:=by apply (div_le_iff₀ (by norm_num:(0:ℝ)<100000000)).mpr;linarith
  have hg:=ground_state T hinv c (fun _ _=>abs_nonneg _) hsym V hV ((t:ℝ)/100000000) (by simpa using hrow) u
  exact le_trans hg (selected_energy_le r u (cutAt s h) (cutAt_inj s h) (cutAt_invariant s h))

#print axioms thin_bound
end
end Pancake
