module
public import TerminalMachine
public import OptimalSeedInput
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
@[expose] public section
noncomputable section

namespace OptimalModPR
open scoped BigOperators
open Filter
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- On every label the standard independent binary PR box has
joint mass 1/2 when parity is correct and zero otherwise; a query
by just one end has uniform marginal 1/2. The only extra condition
below when the label is present on both ends is exactly that parity. -/
def rawLabelWeight (tr:List Query)(b:Word)(y:Bool)(j:ℕ):ℝ :=
  if ∀ q∈tr,q.label=j→q.label < b.length→bitAt b q.label=rawBit q y
  then 1/2 else 0

/-- Product of the actual independent resource probabilities on
the union of labels of two stopped local paths. The query tree
chooses inputs on each side before the corresponding local output.
The Alice trace has no repeated label and Bob reads in increasing order. -/
def rawLeafProduct (tr:List Query)(a b:Word)(y:Bool):ℝ :=
  ∏ j∈Finset.range (max a.length b.length),rawLabelWeight tr b y j

local instance (tr:List Query)(v:Word)(y:Bool):Decidable (rawCompatible tr v y):=
  Classical.propDecidable _

theorem leaf_product_formula (tr:List Query)(a b:Word)(y:Bool):
    rawLeafProduct tr a b y=
      if rawCompatible tr b y then (1/2:ℝ)^(max a.length b.length) else 0 := by
  classical
  unfold rawLeafProduct
  by_cases h:rawCompatible tr b y
  · rw [ite_eq_left h]
    have hs : ∀ j,rawLabelWeight tr b y j=1/2 := by
      intro j
      unfold rawLabelWeight
      rw [ite_eq_left]
      intro q hq _ hlt
      exact h q hq hlt
    simp only [hs,Finset.prod_const,Finset.card_range]
  · rw [ite_eq_right h]
    unfold rawCompatible at h
    push Not at h
    obtain ⟨q,hq,hlt,hpar⟩:=h
    apply Finset.prod_eq_zero (i:=q.label)
    · exact Finset.mem_range.mpr (by omega)
    · unfold rawLabelWeight
      apply ite_eq_right
      intro he
      exact hpar (he q hq rfl hlt)

theorem physical_leaf_mass {d:ℕ}(hd:2 ≤ d)(x y:Bool)(n i m j:ℕ)
    (hi:i < (accepted d (n+1)).length)(hj:j < (accepted d (m+1)).length):
    rawLeafProduct (terminalTrace d x n i) (acceptedWord d n i)
        (acceptedWord d m j) y=
      if m=n ∧ j=bobWordIndex d n x y i then 1/(2:ℝ)^(n+1) else 0 := by
  classical
  rw [leaf_product_formula]
  have hu:=raw_terminal_unique hd x y n i m j hi hj
  by_cases h:rawCompatible (terminalTrace d x n i) (acceptedWord d m j) y
  · rw [ite_eq_left h]
    obtain ⟨hm,hw⟩:=hu.mp h
    subst m
    have hJ:bobWordIndex d n x y i < (accepted d (n+1)).length:=
      bobWordIndex_lt hi x y
    have he:j=bobWordIndex d n x y i:=
      wordAt_injective (accepted_path d (n+1)).2.1 hj hJ hw
    rw [ite_eq_left ⟨rfl,he⟩,acceptedWord_length hi,acceptedWord_length hj,
      max_self,div_pow,one_pow]
  · rw [ite_eq_right h]
    have hn:¬(m=n ∧ j=bobWordIndex d n x y i):=by
      rintro ⟨hm,he⟩
      subst m
      apply h
      apply hu.mpr
      exact ⟨rfl,by rw [he];rfl⟩
    rw [ite_eq_right hn]

/-- Count distinct resource boxes used, not the sum of Alice and Bob's
local calls. On every actual nonzero terminal pair both use exactly
the same initial consecutive set of labels. -/
def distinctLabels (tr:List Query)(b:Word):Finset ℕ :=
  (tr.map Query.label).toFinset ∪ Finset.range b.length

theorem leaf_distinct_cost {d:ℕ}(hd:2 ≤ d)(x y:Bool)(n i m j:ℕ)
    (hi:i < (accepted d (n+1)).length)(hj:j < (accepted d (m+1)).length)
    (h:rawCompatible (terminalTrace d x n i) (acceptedWord d m j) y):
    (distinctLabels (terminalTrace d x n i) (acceptedWord d m j)).card=n+1 := by
  obtain ⟨hm,_⟩:=(raw_terminal_unique hd x y n i m j hi hj).mp h
  subst m
  obtain ⟨f,_,htr,_⟩:=terminal_trace hd x n i hi
  have hs:(terminalTrace d x n i |>.map Query.label).toFinset=Finset.range (n+1):=by
    ext k
    rw [List.mem_toFinset,htr.2.1,Finset.mem_range]
    simp
  unfold distinctLabels
  rw [hs,acceptedWord_length hj,Finset.union_self,Finset.card_range]

variable {d:ℕ} [NeZero d]

def labelA (d n i:ℕ):ZMod d := cycleLabel d (residualCount d (n+1)) i

/-- The actual Alice matching and Bob decoder give precisely the
mod-d target relation, at every accepted group. -/
theorem terminal_label_relation (hd:2 ≤ d)(n:ℕ)(ha:d ≤ 2*residualCount d n)
    (x y:Bool)(i:Fin d):
    bobLabel d n y (bobWordIndex d n x y i.val)=
      labelA d n i.val+(if x && y then 1 else 0) := by
  have hs:(accepted d (n+1)).length=d:=by
    rw [accepted_length hd n,ite_eq_left ha]
  cases x <;> cases y <;> simp [bobLabel,bobIndex,bobWordIndex,acceptedMate,labelA,hs]
  · rw [mate_involutive i.isLt false]
  · exact cycleLabel_increment hd i.isLt

/-- Genuine counted joint cylinder mass at one stopped depth. The
sum ranges over all actual Alice and Bob accepted words when there
is an accepted group; such a group has exactly d distinct words. -/
def physicalAt (d n:ℕ)(x y:Bool)(a b:ZMod d):ℝ :=
  if d ≤ 2*residualCount d n then
    ∑ i:Fin d,∑ j:Fin d,
      if labelA d n i.val=a ∧ bobLabel d n y j.val=b then
        rawLeafProduct (terminalTrace d x n i.val) (acceptedWord d n i.val)
          (acceptedWord d n j.val) y
      else 0
  else 0

def targetCell (d:ℕ)(x y:Bool)(a b:ZMod d):ℝ :=
  if b=a+(if x && y then 1 else 0) then 1/(d:ℝ) else 0

/-- Exact raw cylinder law, not just the matching relation. -/
theorem physicalAt_exact (hd:2 ≤ d)(n:ℕ)(x y:Bool)(a b:ZMod d):
    physicalAt d n x y a b=acceptedMass d n * targetCell d x y a b := by
  classical
  by_cases ha:d ≤ 2*residualCount d n
  · have hs:(accepted d (n+1)).length=d:=by
      rw [accepted_length hd n,ite_eq_left ha]
    have he (i:Fin d) :
        (∑ j:Fin d,
          if labelA d n i.val=a ∧ bobLabel d n y j.val=b then
            rawLeafProduct (terminalTrace d x n i.val) (acceptedWord d n i.val)
              (acceptedWord d n j.val) y else 0)=
          if labelA d n i.val=a ∧ b=a+(if x&&y then 1 else 0)
          then 1/(2:ℝ)^(n+1) else 0 := by
      have hi:i.val < (accepted d (n+1)).length:=by rw [hs];exact i.isLt
      have hJ:=bobWordIndex_lt hi x y
      have hJ':bobWordIndex d n x y i.val < d:=by rwa [hs] at hJ
      let j0:Fin d:=⟨bobWordIndex d n x y i.val,hJ'⟩
      rw [Finset.sum_eq_single j0]
      · have hj:j0.val < (accepted d (n+1)).length:=by rw [hs];exact j0.isLt
        have hmass:=physical_leaf_mass hd x y n i.val n j0.val hi hj
        have hm:rawLeafProduct (terminalTrace d x n i.val) (acceptedWord d n i.val)
            (acceptedWord d n j0.val) y=1/(2:ℝ)^(n+1):=by
          simpa [j0] using hmass
        have hlabel:bobLabel d n y j0.val=
            labelA d n i.val+(if x&&y then 1 else 0):=
          terminal_label_relation hd n ha x y i
        rw [hlabel,hm]
        by_cases hA:labelA d n i.val=a
        · rw [hA]
          by_cases hB:b=a+(if x&&y then 1 else 0)
          · rw [ite_eq_left ⟨rfl,hB.symm⟩,ite_eq_left ⟨rfl,hB⟩]
          · rw [ite_eq_right (fun h=>hB h.2.symm),ite_eq_right (fun h=>hB h.2)]
        · simp [hA]
      · intro j _ hn
        have hj:j.val < (accepted d (n+1)).length:=by rw [hs];exact j.isLt
        have hne:j.val≠bobWordIndex d n x y i.val:=fun h=>hn (Fin.ext h)
        have hmass:=physical_leaf_mass hd x y n i.val n j.val hi hj
        simp [hne] at hmass
        simp [hmass]
      · simp
    unfold physicalAt
    rw [ite_eq_left ha]
    simp_rw [he]
    unfold targetCell acceptedMass
    rw [hs]
    by_cases hrel:b=a+(if x&&y then 1 else 0)
    · rw [ite_eq_left hrel]
      have hb:Function.Bijective (fun i:Fin d=>labelA d n i.val):=
        cycleLabel_bijective hd
      obtain ⟨i,hi⟩:=hb.2 a
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left ⟨hi,hrel⟩]
        have hdR:(d:ℝ)≠0:=by exact_mod_cast NeZero.ne d
        field_simp [hdR]
      · intro j _ hne
        have hn:labelA d n j.val≠a:=fun h=>hne (hb.1 (h.trans hi.symm))
        simp [hn]
      · simp
    · rw [ite_eq_right hrel,mul_zero]
      apply Finset.sum_eq_zero
      intro i _
      apply ite_eq_right
      exact fun h=>hrel h.2
  · simp [physicalAt,ha,acceptedMass,accepted_length hd n]

/-- All depths are mutually exclusive actual stopping cylinders,
and every compatible joint terminal path has equal depths. -/
def physicalFinal (d:ℕ)(x y:Bool)(a b:ZMod d):ℝ :=
  ∑' n:ℕ,physicalAt d n x y a b

theorem exact_final_law (hd:2 ≤ d)(x y:Bool)(a b:ZMod d):
    physicalFinal d x y a b=targetCell d x y a b := by
  unfold physicalFinal
  simp_rw [physicalAt_exact hd]
  rw [tsum_mul_right,(accepted_total hd).tsum_eq,one_mul]

/-- Mean distinct resource count from the actual positive integer
stopping distribution. Both local parties halt at the same depth. -/
def protocolMean (d:ℕ):ℝ := ∑' n:ℕ,(n+1:ℝ)*acceptedMass d n

lemma weighted_prefix (hd:2 ≤ d)(N:ℕ):
    (∑ n∈Finset.range N,(n+1:ℝ)*acceptedMass d n)=
      (∑ n∈Finset.range N,optimalTail d n)-(N:ℝ)*optimalTail d N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ,acceptance_mass_step hd,
      Nat.cast_succ]
    ring

lemma weighted_tail_zero (hd:2 ≤ d):
    Tendsto (fun n:ℕ=>(n:ℝ)*optimalTail d n) atTop (nhds 0) := by
  have hg:Tendsto (fun n:ℕ=>(n:ℝ)*(1/2:ℝ)^n) atTop (nhds 0):=
    tendsto_self_mul_const_pow_of_lt_one (by norm_num) (by norm_num)
  have hh:Tendsto (fun n:ℕ=>(d:ℝ)*((n:ℝ)*(1/2:ℝ)^n)) atTop (nhds 0):=by
    simpa using hg.const_mul (d:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
  · intro n
    unfold optimalTail
    positivity
  · intro n
    have hr:(residualCount d n:ℝ) ≤ d:=by
      exact_mod_cast (residue_lt (by omega : 0 < d) n).le
    change (n:ℝ)*optimalTail d n ≤ (d:ℝ)*((n:ℝ)*(1/2:ℝ)^n)
    unfold optimalTail
    rw [div_pow,one_pow]
    have hp:0 ≤ (n:ℝ)/(2:ℝ)^n:=by positivity
    calc
      _=((n:ℝ)/(2:ℝ)^n)*residualCount d n:=by ring
      _ ≤ ((n:ℝ)/(2:ℝ)^n)*d:=mul_le_mul_of_nonneg_left hr hp
      _=_:=by ring

theorem exact_mean_hasSum (hd:2 ≤ d):
    HasSum (fun n:ℕ=>(n+1:ℝ)*acceptedMass d n) (optimalMean d) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n=>by unfold acceptedMass;positivity) _).mpr
  have hT := (hasSum_iff_tendsto_nat_of_nonneg
    (fun n=>by unfold optimalTail;positivity) (optimalMean d)).mp
    (optimalTail_summable (by omega : 0 < d)).hasSum
  have hh:=hT.sub (weighted_tail_zero hd)
  simpa only [weighted_prefix hd,sub_zero] using hh

theorem protocolMean_optimal (hd:2 ≤ d):protocolMean d=optimalMean d :=
  (exact_mean_hasSum hd).tsum_eq

/-- Exact all-alphabet optimal finite-expected PR conversion. The
upper part is literally a local delayed-bit instruction tree and
ordinary sequential Bob queries, with the standard independent
resource product law. The lower part against arbitrary ordinary
random seeds is ordinary_seed_expected_lower. -/
theorem optimal_exact_modular_conversion (hd:2 ≤ d):
    (∀ x y (a b:ZMod d),physicalFinal d x y a b=targetCell d x y a b) ∧
    HasSum (acceptedMass d) 1 ∧
    protocolMean d=optimalMean d ∧
    (∀ x y n i m j, i < (accepted d (n+1)).length →
      j < (accepted d (m+1)).length →
      rawCompatible (terminalTrace d x n i) (acceptedWord d m j) y →
      m=n ∧ (distinctLabels (terminalTrace d x n i) (acceptedWord d m j)).card=n+1) := by
  refine ⟨exact_final_law hd,accepted_total hd,protocolMean_optimal hd,?_⟩
  intro x y n i m j hi hj h
  exact ⟨((raw_terminal_unique hd x y n i m j hi hj).mp h).1,
    leaf_distinct_cost hd x y n i m j hi hj h⟩

#print axioms leaf_product_formula
#print axioms physical_leaf_mass
#print axioms exact_final_law
#print axioms protocolMean_optimal
#print axioms optimal_exact_modular_conversion
#print axioms ordinary_seed_expected_lower
#print axioms ordinary_seed_expected_lower_at_input
end OptimalModPR
