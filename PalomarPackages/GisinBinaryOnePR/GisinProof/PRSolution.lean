module
public import GisinProof.PRScenario
@[expose] public section
noncomputable section

open scoped BigOperators
namespace AllPartialPR
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 3000000

theorem expected_pole {q:ℝ}{N m K:ℕ}(hm:0<m)
    (w:Fin K→ℝ)(a:Fin K→AInput N (2*m)→Wire)(b:Fin K→BInput N (2*m)→Wire)
    (hP:∀ x y o p, bornFormula q (aDir q N m x) (bDir q N m y) o p =
      avgCount w (fun z=>a z x) (fun z=>b z y) o p) :
    (∑ z,w z*((2-(plusCount (b z none):ℝ))/2)) = loss q := by
  let x:AInput N (2*m):=⟨0,⟨0,by omega⟩⟩
  calc
    _ = avgCount w (fun z=>a z x) (fun z=>b z none) true false +
        avgCount w (fun z=>a z x) (fun z=>b z none) false false := by
      unfold avgCount
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z hz
      have h:=count_second_minus (a z x) (b z none)
      have hnat : count (a z x) (b z none) true false+
          count (a z x) (b z none) false false+plusCount (b z none)=2 := by
        have hp:=plus_le_two (b z none)
        omega
      have hr : (count (a z x) (b z none) true false:ℝ)+
          (count (a z x) (b z none) false false:ℝ)+(plusCount (b z none):ℝ)=2 := by
        exact_mod_cast hnat
      have hc: (count (a z x) (b z none) true false:ℝ)+
          (count (a z x) (b z none) false false:ℝ)=2-(plusCount (b z none):ℝ) := by
        linarith
      rw [←hc]
      ring
    _ = _ := by
      rw [←hP x none true false,←hP x none false false]
      exact formula_pole_minus q (aDir q N m x)

theorem expected_score {q:ℝ}(hq:0<q){N m K:ℕ}(hm:0<m)
    (w:Fin K→ℝ)(a:Fin K→AInput N (2*m)→Wire)(b:Fin K→BInput N (2*m)→Wire)
    (hP:∀ x y o p, bornFormula q (aDir q N m x) (bDir q N m y) o p =
      avgCount w (fun z=>a z x) (fun z=>b z y) o p) :
    (∑ z,w z*(badTotal (liftGrid (show 0<2*m by omega) (a z) (b z)):ℝ)) =
      physicalScore q N m := by
  let g (z:Fin K):=liftGrid (show 0<2*m by omega) (a z) (b z)
  change (∑ z,w z*(badTotal (g z):ℝ))=_
  rw [weighted_grid_expand]
  have hv (r j:ℕ)(hr:r<2*N)(hj:j≤2*m) :
      (∑ z,w z*(badCount ((g z).v r j) ((g z).v (r+1) j):ℝ))=0 := by
    dsimp [g]
    rw [match_grid_up hq hm w a b hP hr hj hj,formula_grid_same hq]
    ring
  have hd (r j:ℕ)(hr:r<2*N)(hj:j<2*m) :
      (∑ z,w z*(badCount ((g z).v r j) ((g z).v (r+1) (j+1)):ℝ))+
      (∑ z,w z*(badCount ((g z).v r (j+1)) ((g z).v (r+1) j):ℝ))=
      (trans q*radius q N r*radius q N (r+1))*
        (1-dot2 (azimuth m j) (azimuth m (j+1))) := by
    dsimp [g]
    rw [match_grid_up hq hm w a b hP hr (by omega) (by omega),
      match_grid_up hq hm w a b hP hr (by omega) (by omega)]
    rw [formula_grid_up hq,formula_grid_up hq]
    unfold dot2
    ring
  have hs (j:ℕ)(hj:j≤2*m) :
      (∑ z,w z*(neqCount (flip (g z).pole) ((g z).v 0 j):ℝ))=
      1-height q N (2*N) := by
    unfold neqCount
    rw [weighted_add,twice_avg,twice_avg]
    -- Keep the lifted row intact for the two comparison identities.
    change 2*avgCount w (fun z=>flip (b z none)) (fun z=>(g z).v 0 j) true false+
      2*avgCount w (fun z=>flip (b z none)) (fun z=>(g z).v 0 j) false true=_
    dsimp [g]
    rw [match_grid_south hq hm w a b hP hj,match_grid_south hq hm w a b hP hj]
    have h:=formula_end_south hq N m j
    linarith
  have hn (j:ℕ)(hj:j≤2*m) :
      (∑ z,w z*(neqCount ((g z).v (2*N) j) (g z).pole:ℝ))=
      1-height q N (2*N) := by
    unfold neqCount
    rw [weighted_add,twice_avg,twice_avg]
    change 2*avgCount w (fun z=>(g z).v (2*N) j) (fun z=>b z none) true false+
      2*avgCount w (fun z=>(g z).v (2*N) j) (fun z=>b z none) false true=_
    dsimp [g]
    rw [match_grid_north hq hm w a b hP hj,match_grid_north hq hm w a b hP hj]
    have h:=formula_end_north q N m j
    linarith
  have hrows :
      (∑ r∈Finset.range (2*N),
        ((∑ j∈Finset.range (2*m+1),∑ z,w z*(badCount ((g z).v r j) ((g z).v (r+1) j):ℝ))+
        (∑ j∈Finset.range (2*m),
          ((∑ z,w z*(badCount ((g z).v r j) ((g z).v (r+1) (j+1)):ℝ))+
           (∑ z,w z*(badCount ((g z).v r (j+1)) ((g z).v (r+1) j):ℝ)))))) =
      trans q*latSum q N*azSum m := by
    calc
      _ = ∑ r∈Finset.range (2*N),trans q*(radius q N r*radius q N (r+1))*azSum m := by
        apply Finset.sum_congr rfl
        intro r hr
        have hr':r<2*N:=Finset.mem_range.mp hr
        have hvsum : (∑ j∈Finset.range (2*m+1),∑ z,w z*(badCount ((g z).v r j) ((g z).v (r+1) j):ℝ))=0:=by
          apply Finset.sum_eq_zero
          intro j hj
          exact hv r j hr' (by have:=Finset.mem_range.mp hj; omega)
        rw [hvsum,zero_add]
        unfold azSum
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [hd r j hr' (Finset.mem_range.mp hj)]
        ring
      _ = _ := by
        unfold latSum
        rw [Finset.mul_sum,Finset.sum_mul]
    -- all mixed finite sums were expanded explicitly above
  have hends :
      (∑ j∈Finset.range (2*m+1),
        ((∑ z,w z*(neqCount (flip (g z).pole) ((g z).v 0 j):ℝ))+
         (∑ z,w z*(neqCount ((g z).v (2*N) j) (g z).pole:ℝ)))) =
      2*(2*(m:ℝ)+1)*(1-height q N (2*N)) := by
    calc
      _ = ∑ j∈Finset.range (2*m+1),2*(1-height q N (2*N)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj':j≤2*m:=by have:=Finset.mem_range.mp hj; omega
        rw [hs j hj',hn j hj']
        ring
      _ = _ := by simp; push_cast; ring
  rw [hrows,hends]
  rfl

/-- Explicit representative measurement scenario of the original Born table. -/
def target (q:ℝ)(N m:ℕ) : AInput N (2*m)→BInput N (2*m)→Bool→Bool→ℝ :=
  fun x y o p=>Born q (aDir q N m x) (bDir q N m y) o p

/-- Every genuinely partially entangled pure two-qubit state fails exact
    single-PR simulation on a finite set of actual local projective measurements. -/
theorem all_partial_no_one_PR (q:ℝ)(hq:0<q)(h1:q<1) :
    ∃ N m:ℕ,0<N∧0<m∧¬OnePR (target q N m) := by
  obtain ⟨N,m,hN,hm,hlt⟩:=choose_small_score hq h1
  refine ⟨N,m,hN,hm,?_⟩
  intro h
  obtain ⟨K,w,a,b,hw,hs,hP⟩:=onePR_canonical h
  have hp : ∀ x y o p, bornFormula q (aDir q N m x) (bDir q N m y) o p =
      avgCount w (fun z=>a z x) (fun z=>b z y) o p := by
    intro x y o p
    rw [←born_formula]
    exact hP x y o p
  have hb:=weighted_bound
    (fun z=>liftGrid (show 0<2*m by omega) (a z) (b z)) w hw (by omega)
  change (∑ z,w z*((2-(plusCount (b z none):ℝ))/2)) ≤
    ∑ z,w z*(badTotal (liftGrid (show 0<2*m by omega) (a z) (b z)):ℝ) at hb
  rw [expected_pole hm w a b hp,expected_score hq hm w a b hp] at hb
  exact (not_lt_of_ge hb) hlt

#print axioms all_partial_no_one_PR
end AllPartialPR
