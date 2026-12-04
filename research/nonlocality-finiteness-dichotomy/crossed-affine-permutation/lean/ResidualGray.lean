module
public import OptimalLower
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.BigOperators.Field
@[expose] public section
noncomputable section

open scoped BigOperators
open Filter
namespace OptimalModPR
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Word := List Bool
def wordAt (P:List Word)(i:ℕ):Word := P.getD i []
def bitAt (w:Word)(i:ℕ):Bool := w.getD i false

/-- Exact one-bit difference, including the length and which bit differs. -/
def DiffAt (u v:Word)(t:ℕ):Prop :=
  u.length=v.length ∧ t<u.length ∧
  ∀ j,j<u.length→bitAt v j=(if j=t then !bitAt u j else bitAt u j)

lemma bit_snoc_old (u:Word)(b:Bool){j:ℕ}(h:j<u.length) :
    bitAt (u++[b]) j=bitAt u j := by
  unfold bitAt
  exact List.getD_append u [b] false j h

lemma bit_snoc_last (u:Word)(b:Bool) :
    bitAt (u++[b]) u.length=b := by
  unfold bitAt
  rw [List.getD_append_right u [b] false u.length (le_refl _),Nat.sub_self]
  simp

lemma diff_symm {u v:Word}{t:ℕ}(h:DiffAt u v t) : DiffAt v u t := by
  refine ⟨h.1.symm,h.1▸h.2.1,?_⟩
  intro j hj
  have h0:=h.2.2 j (by simpa [h.1] using hj)
  by_cases he:j=t
  · simp [he] at h0 ⊢
    cases bitAt u j <;> simp_all
  · simpa [he] using h0.symm

lemma diff_snoc_same {u v:Word}{t:ℕ}(h:DiffAt u v t)(b:Bool) :
    DiffAt (u++[b]) (v++[b]) t := by
  obtain ⟨hlen,ht,hs⟩:=h
  refine ⟨by simp [hlen],by simp; omega,?_⟩
  intro j hj
  have hj' : j<u.length+1 := by simpa using hj
  by_cases hlt:j<u.length
  · have hv:j<v.length := by omega
    rw [bit_snoc_old v b hv,bit_snoc_old u b hlt]
    exact hs j hlt
  · have he:j=u.length:=by omega
    have hv:j=v.length:=by omega
    have hne:j≠t := by omega
    have hb1:bitAt (v++[b]) j=b:=by rw [hv,bit_snoc_last]
    have hb2:bitAt (u++[b]) j=b:=by rw [he,bit_snoc_last]
    simp [hne,hb1,hb2]

lemma diff_snoc_flip (u:Word) :
    DiffAt (u++[false]) (u++[true]) u.length := by
  refine ⟨by simp,by simp,?_⟩
  intro j hj
  have hj' : j<u.length+1 := by simpa using hj
  by_cases hlt:j<u.length
  · rw [bit_snoc_old _ _ hlt,bit_snoc_old _ _ hlt]
    simp [ne_of_lt hlt]
  · have he:j=u.length:=by omega
    subst j
    simp [bit_snoc_last]

/-- The reflected Gray lift: append fresh bit zero in the old order
and bit one in reverse order. -/
def lift (P:List Word):List Word :=
  P.map (fun w=>w++[false]) ++ P.reverse.map (fun w=>w++[true])

@[simp] theorem lift_length (P:List Word):(lift P).length=2*P.length := by
  simp [lift]; omega

lemma snoc_injective (b:Bool) : Function.Injective (fun w:Word=>w++[b]) :=
  fun u v h=>(List.append_left_inj [b]).mp h

lemma lift_nodup {P:List Word}(h:P.Nodup) : (lift P).Nodup := by
  unfold lift
  apply List.nodup_append'.mpr
  refine ⟨h.map (snoc_injective false),(List.nodup_reverse.mpr h).map (snoc_injective true),?_⟩
  intro w h0 h1
  obtain ⟨u,hu,he0⟩:=List.mem_map.mp h0
  obtain ⟨v,hv,he1⟩:=List.mem_map.mp h1
  have he:=he0.trans he1.symm
  have hh:=congrArg List.getLast? he
  simp at hh

lemma lift_mem_iff {P:List Word}{w:Word} :
    w∈lift P ↔ ∃ u∈P,∃ b:Bool,w=u++[b] := by
  unfold lift
  rw [List.mem_append]
  constructor
  · rintro (h|h)
    · obtain ⟨u,hu,he⟩:=List.mem_map.mp h
      exact ⟨u,hu,false,he.symm⟩
    · obtain ⟨u,hu,he⟩:=List.mem_map.mp h
      exact ⟨u,by simpa using hu,true,he.symm⟩
  · rintro ⟨u,hu,b,rfl⟩
    cases b
    · exact Or.inl (List.mem_map.mpr ⟨u,hu,rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨u,by simpa using hu,rfl⟩)

lemma wordAt_mem {P:List Word}{i:ℕ}(hi:i<P.length) : wordAt P i∈P := by
  unfold wordAt
  rw [List.getD_eq_getElem P [] hi]
  exact List.getElem_mem hi

lemma wordAt_map {P:List Word}{i:ℕ}(hi:i<P.length)(b:Bool) :
    wordAt (P.map (fun w=>w++[b])) i=wordAt P i++[b] := by
  unfold wordAt
  rw [List.getD_eq_getElem _ _ (by simpa using hi),List.getD_eq_getElem _ _ hi]
  simp

lemma wordAt_reverse {P:List Word}{i:ℕ}(hi:i<P.length) :
    wordAt P.reverse i=wordAt P (P.length-1-i) := by
  unfold wordAt
  rw [List.getD_reverse i hi]

lemma lift_at_zero {P:List Word}{i:ℕ}(hi:i<P.length) :
    wordAt (lift P) i=wordAt P i++[false] := by
  unfold lift wordAt
  rw [List.getD_append _ _ _ _ (by simpa using hi)]
  exact wordAt_map hi false

lemma lift_at_one {P:List Word}{i:ℕ}(hi:i<P.length) :
    wordAt (lift P) (2*P.length-1-i)=wordAt P i++[true] := by
  unfold lift
  have h1:P.length≤2*P.length-1-i:=by omega
  unfold wordAt
  rw [List.getD_append_right _ _ _ _ (by simpa using h1)]
  simp only [List.length_map]
  have he:2*P.length-1-i-P.length=P.length-1-i:=by omega
  rw [he]
  change wordAt (P.reverse.map (fun w=>w++[true])) (P.length-1-i)=_
  rw [wordAt_map (by simp; omega) true,wordAt_reverse (by omega)]
  congr 2
  omega

lemma wordAt_take {P:List Word}{k i:ℕ}(hi:i<(P.take k).length) :
    wordAt (P.take k) i=wordAt P i := by
  unfold wordAt
  rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ (by
    have := List.length_take_le' k P; omega)]
  simp

lemma wordAt_drop {P:List Word}{k i:ℕ}(hi:i<(P.drop k).length) :
    wordAt (P.drop k) i=wordAt P (k+i) := by
  unfold wordAt
  rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ (by
    rw [List.length_drop] at hi; omega)]
  simp [Nat.add_comm]

def PathOK (P:List Word)(n:ℕ):Prop :=
  (∀ w∈P,w.length=n) ∧ P.Nodup ∧
  ∀ i,i+1<P.length→∃ t,DiffAt (wordAt P i) (wordAt P (i+1)) t

/-- Reflection preserves the one-bit-neighbour property, including
the middle join where precisely the newly appended bit differs. -/
theorem lift_path {P:List Word}{n:ℕ}(h:PathOK P n) : PathOK (lift P) (n+1) := by
  refine ⟨?_,lift_nodup h.2.1,?_⟩
  · intro w hw
    obtain ⟨u,hu,b,he⟩:=lift_mem_iff.mp hw
    rw [he,List.length_append,h.1 u hu]
    simp
  · intro i hi
    rw [lift_length] at hi
    by_cases hleft:i+1<P.length
    · obtain ⟨t,ht⟩:=h.2.2 i hleft
      refine ⟨t,?_⟩
      rw [lift_at_zero (by omega),lift_at_zero hleft]
      exact diff_snoc_same ht false
    · by_cases hjoin:i+1=P.length
      · have h0:i<P.length:=by omega
        have he:i+1=2*P.length-1-i:=by omega
        refine ⟨n,?_⟩
        rw [lift_at_zero h0,he,lift_at_one h0]
        have hlen:(wordAt P i).length=n:=h.1 _ (wordAt_mem h0)
        rw [←hlen]
        exact diff_snoc_flip _
      · let j:=2*P.length-2-i
        have hj:j+1<P.length:=by dsimp [j]; omega
        have h1:i=2*P.length-1-(j+1):=by dsimp [j]; omega
        have h2:i+1=2*P.length-1-j:=by dsimp [j]; omega
        obtain ⟨t,ht⟩:=h.2.2 j hj
        refine ⟨t,?_⟩
        rw [h2,h1,lift_at_one hj,lift_at_one (by omega)]
        exact diff_snoc_same (diff_symm ht) true

lemma take_path {P:List Word}{n:ℕ}(h:PathOK P n)(k:ℕ) : PathOK (P.take k) n := by
  refine ⟨fun w hw=>h.1 w (List.mem_of_mem_take hw),
    h.2.1.sublist (List.take_sublist k P),?_⟩
  intro i hi
  have hlen:=List.length_take_le' k P
  rw [wordAt_take (by omega),wordAt_take hi]
  exact h.2.2 i (by omega)

lemma drop_path {P:List Word}{n:ℕ}(h:PathOK P n)(k:ℕ) : PathOK (P.drop k) n := by
  refine ⟨fun w hw=>h.1 w (List.mem_of_mem_drop hw),
    h.2.1.sublist (List.drop_sublist k P),?_⟩
  intro i hi
  rw [wordAt_drop (by omega),wordAt_drop hi]
  have hlt:k+i+1<P.length:=by rw [List.length_drop] at hi; omega
  have he:k+(i+1)=k+i+1:=by omega
  rw [he]
  exact h.2.2 (k+i) hlt

/-- Keep exactly the remainder prefix after each reflected lift.
The last d words are accepted whenever enough words are present. -/
def residual (d:ℕ):ℕ→List Word
  | 0=>[[]]
  | n+1=>(lift (residual d n)).take (residualCount d (n+1))

def accepted (d:ℕ):ℕ→List Word
  | 0=>[]
  | n+1=>(lift (residual d n)).drop (residualCount d (n+1))

lemma residue_step (d n:ℕ) :
    residualCount d (n+1)=(2*residualCount d n)%d := by
  unfold residualCount
  rw [pow_succ',Nat.mul_mod_mod]

lemma residue_lt {d:ℕ}(hd:0<d)(n:ℕ):residualCount d n<d :=
  Nat.mod_lt _ hd

lemma residue_step_le (d n:ℕ) :
    residualCount d (n+1)≤2*residualCount d n := by
  rw [residue_step]
  exact Nat.mod_le _ _

/-- The actual count of residual prefixes is the optimal fair-bit
remainder at every level, not a numerical approximation. -/
theorem residual_length {d:ℕ}(hd:2≤d)(n:ℕ):
    (residual d n).length=residualCount d n := by
  induction n with
  | zero =>
    simp [residual,residualCount,Nat.mod_eq_of_lt (by omega : 1<d)]
  | succ n ih =>
    rw [residual,List.length_take,lift_length,ih]
    exact Nat.min_eq_left (residue_step_le d n)

theorem accepted_length {d:ℕ}(hd:2≤d)(n:ℕ):
    (accepted d (n+1)).length=
      if d≤2*residualCount d n then d else 0 := by
  rw [accepted,List.length_drop,lift_length,residual_length hd,residue_step]
  have hr:=residue_lt (by omega : 0<d) n
  by_cases h:d≤2*residualCount d n
  · rw [ite_eq_left h,Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [ite_eq_right h,Nat.mod_eq_of_lt (by omega)]
    omega

theorem residual_path (d n:ℕ):PathOK (residual d n) n := by
  induction n with
  | zero =>
    refine ⟨by simp [residual],by simp [residual],?_⟩
    intro i hi
    simp [residual] at hi
  | succ n ih =>
    exact take_path (lift_path ih) _

theorem accepted_path (d n:ℕ):PathOK (accepted d n) n := by
  cases n with
  | zero => simp [accepted,PathOK]
  | succ n => exact drop_path (lift_path (residual_path d n)) _

theorem lift_split (d n:ℕ):
    residual d (n+1)++accepted d (n+1)=lift (residual d n) := by
  exact List.take_append_drop _ _

theorem residual_accepted_disjoint (d n:ℕ):
    List.Disjoint (residual d n) (accepted d n) := by
  cases n with
  | zero => simp [accepted]
  | succ n =>
    apply List.disjoint_of_nodup_append
    rw [lift_split]
    exact (lift_path (residual_path d n)).2.1

lemma prior_prefix_residual (d n:ℕ)(w:Word)(hw:w∈residual d (n+1)) :
    w.take n∈residual d n := by
  have hwl:w∈lift (residual d n):=List.mem_of_mem_take hw
  obtain ⟨u,hu,b,h⟩:=lift_mem_iff.mp hwl
  have hlen:= (residual_path d n).1 u hu
  have ht:(u++[b]).take n=u:=by
    rw [←hlen,List.take_append_of_le_length (le_refl _),List.take_length]
  rwa [h,ht]

lemma prior_prefix_accepted (d n:ℕ)(w:Word)(hw:w∈accepted d (n+1)) :
    w.take n∈residual d n := by
  have hwl:w∈lift (residual d n):=List.mem_of_mem_drop hw
  obtain ⟨u,hu,b,h⟩:=lift_mem_iff.mp hwl
  have hlen:= (residual_path d n).1 u hu
  have ht:(u++[b]).take n=u:=by
    rw [←hlen,List.take_append_of_le_length (le_refl _),List.take_length]
  rwa [h,ht]

lemma all_prior_residual {d n m:ℕ}(hn:n≤m)(w:Word)(hw:w∈residual d m):
    w.take n∈residual d n := by
  induction m generalizing w with
  | zero =>
    have he:n=0:=by omega
    subst n
    simp [residual]
  | succ m ih =>
    by_cases he:n=m+1
    · subst n
      have hl: w.length=m+1:=(residual_path d (m+1)).1 w hw
      have ht:w.take (m+1)=w:=by rw [←hl,List.take_length]
      rwa [ht]
    · have hn':n≤m:=by omega
      have hh:=ih hn' (w.take m) (prior_prefix_residual d m w hw)
      simpa [List.take_take,Nat.min_eq_left hn'] using hh

/-- Distinct accepted depths give disjoint prefix cylinders. -/
theorem acceptance_prefix_free {d n m:ℕ}(hn:n<m)
    {u v:Word}(hu:u∈accepted d n)(hv:v∈accepted d m) :
    v.take n≠u := by
  cases m with
  | zero => omega
  | succ m =>
    have hnm:n≤m:=by omega
    have hr:=all_prior_residual hnm (v.take m) (prior_prefix_accepted d m v hv)
    have hr':v.take n∈residual d n:=by
      simpa [List.take_take,Nat.min_eq_left hnm] using hr
    intro he
    rw [he] at hr'
    exact (residual_accepted_disjoint d n) hr' hu

/-- The exact leaf probability at a chronological depth. -/
def acceptedMass (d n:ℕ):ℝ := ((accepted d (n+1)).length:ℝ)/(2:ℝ)^(n+1)

theorem acceptance_mass_step {d:ℕ}(hd:2≤d)(n:ℕ):
    acceptedMass d n=optimalTail d n-optimalTail d (n+1) := by
  have hl:=congrArg List.length (lift_split d n)
  simp only [List.length_append,lift_length,residual_length hd] at hl
  have he: ((accepted d (n+1)).length:ℝ)+
      (residualCount d (n+1):ℝ)=2*(residualCount d n:ℝ) := by
    exact_mod_cast (by omega : (accepted d (n+1)).length+
      residualCount d (n+1)=2*residualCount d n)
  unfold acceptedMass optimalTail
  simp only [pow_succ]
  field_simp; linarith

lemma optimalTail_zero {d:ℕ}(hd:2≤d):optimalTail d 0=1 := by
  simp [optimalTail,residualCount,Nat.mod_eq_of_lt (by omega : 1<d)]

theorem acceptance_prefix_mass {d:ℕ}(hd:2≤d)(N:ℕ):
    (∑ n∈Finset.range N,acceptedMass d n)=1-optimalTail d N := by
  induction N with
  | zero => simp [optimalTail_zero hd]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,acceptance_mass_step hd]
    ring

/-- The sum of all prefix-free accepted leaves has probability one.
The corresponding survival probability after N queries is exactly
the remainder tail, whose sum is the optimal expected cost. -/
theorem accepted_total {d:ℕ}(hd:2≤d):HasSum (acceptedMass d) 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n=>by unfold acceptedMass; positivity) 1).mpr
  have hlim: Tendsto (optimalTail d) atTop (nhds 0) :=
    (optimalTail_summable (by omega : 0<d)).tendsto_atTop_zero
  have hc:Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (nhds 1):=tendsto_const_nhds
  have hh:=hc.sub hlim
  simpa [acceptance_prefix_mass hd] using hh

#print axioms lift_path
#print axioms residual_length
#print axioms accepted_length
#print axioms acceptance_prefix_free
#print axioms accepted_total
end OptimalModPR
