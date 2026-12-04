module
public import UnanimousPVM
public import UnanimousGram
public import UnanimousErrors

@[expose] public section
noncomputable section
namespace UnanimousNS
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℝ H]
variable {m k:ℕ}(Q:PVMModel H (2*m+1) k)

def diagonalVec (s:EvenInput (2*m+1))(a:Fin k):H  := 
  Q.event s.val (constant a) Q.psi

lemma diagonalVec_inner (s:EvenInput (2*m+1))(a:Fin k):
    ⟪Q.psi,diagonalVec Q s a⟫_ℝ=‖diagonalVec Q s a‖^2 := 
  Q.event_inner s.val (constant a) Q.psi

/-- Two even inputs cannot be complements when the number of
parties is odd. Different diagonal output labels therefore
give EXACTLY orthogonal branch vectors. -/
lemma different_label_orth (s t:EvenInput (2*m+1))(a b:Fin k)(hab:a≠b):
    ⟪diagonalVec Q s a,diagonalVec Q t b⟫_ℝ=0 := by
  obtain ⟨i,hi⟩ := even_same_site (by omega : (2*m+1)%2=1)
    s.val t.val s.property t.property
  have hs:Q.P i (s.val i) a (diagonalVec Q s a)=diagonalVec Q s a := 
    Q.event_range s.val (constant a) i Q.psi
  have ht:Q.P i (s.val i) a (diagonalVec Q t b)=0 := by
    rw [hi]
    exact Q.event_other_zero t.val (constant b) i a hab Q.psi
  rw [←hs,Q.sym,ht,inner_zero_right]

/-- Literal Born probability of a one-dissent event equals the
squared distance between the omitted and full diagonal vectors. -/
lemma dissent_norm (s:EvenInput (2*m+1))(a:Fin k)(i:Fin (2*m+1)):
    ‖Q.omitted s.val (constant a) i Q.psi-diagonalVec Q s a‖^2=
      dissent Q.behavior s.val a i := by
  let w := Q.omitted s.val (constant a) i Q.psi
  let v := diagonalVec Q s a
  have hv:v=Q.P i (s.val i) a w := Q.event_omit _ _ _ _
  have hinner:⟪w,v⟫_ℝ=‖v‖^2 := by rw [hv,Q.proj_inner]
  have hm := Q.prob_marginal s.val (constant a) i (s.val i)
  have hx:Function.update s.val i (s.val i)=s.val := Function.update_eq_self _ _
  rw [hx] at hm
  have hd:(∑ b:Fin k,Q.prob s.val (Function.update (constant a) i b))=
      dissent Q.behavior s.val a i+‖v‖^2 := by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ a)]
    change dissent Q.behavior s.val a i+Q.prob s.val (Function.update (constant a) i a)=_
    have he:Function.update (constant (n := 2*m+1) a) i a=constant a := 
      Function.update_eq_self _ _
    rw [he]
    rfl
  change ‖w-v‖^2=_
  rw [norm_sub_sq_real,hinner]
  change _=dissent Q.behavior s.val a i
  linarith

lemma odd_alt_norm (s:EvenInput (2*m+1))(a:Fin k)(i:Fin (2*m+1)):
    ‖Q.P i (!s.val i) a (Q.omitted s.val (constant a) i Q.psi)‖^2=
      Q.prob (flip i s.val) (constant a) := by
  unfold PVMModel.prob
  rw [Q.event_omit _ _ i]
  have he:Function.update (constant (n := 2*m+1) a) i a=constant a := 
    Function.update_eq_self _ _
  have ho := Q.omit_update s.val (constant a) i (!s.val i) a Q.psi
  rw [he] at ho
  rw [flip,ho,Function.update_self]
  rfl

lemma alt_projection_bound (s:EvenInput (2*m+1))(a:Fin k)(i:Fin (2*m+1)):
    ‖Q.P i (!s.val i) a (diagonalVec Q s a)‖ ≤ 
      Real.sqrt (dissent Q.behavior s.val a i)+Real.sqrt (Q.prob (flip i s.val) (constant a)) := by
  let w := Q.omitted s.val (constant a) i Q.psi
  let v := diagonalVec Q s a
  let P := Q.P i (!s.val i) a
  have hd:‖v-w‖=Real.sqrt (dissent Q.behavior s.val a i) := by
    rw [norm_sub_rev,←dissent_norm Q s a i]
    exact (Real.sqrt_sq_eq_abs _).trans (abs_of_nonneg (norm_nonneg _)) |>.symm
  have ho:‖P w‖=Real.sqrt (Q.prob (flip i s.val) (constant a)) := by
    rw [←odd_alt_norm Q s a i]
    exact (Real.sqrt_sq_eq_abs _).trans (abs_of_nonneg (norm_nonneg _)) |>.symm
  change ‖P v‖ ≤ _
  calc
    _ = ‖P (v-w)+P w‖ := by rw [map_sub,sub_add_cancel]
    _  ≤  ‖P (v-w)‖+‖P w‖ := norm_add_le _ _
    _  ≤  ‖v-w‖+‖P w‖ := add_le_add_left (Q.proj_contract _ _ _ _) _
    _ = _  := by rw [hd,ho]

lemma same_label_overlap (s t:EvenInput (2*m+1))(a:Fin k)(i:Fin (2*m+1))
    (hi:s.val i≠t.val i):
    |⟪diagonalVec Q s a,diagonalVec Q t a⟫_ℝ| ≤ 
      (Real.sqrt (dissent Q.behavior s.val a i)+Real.sqrt (Q.prob (flip i s.val) (constant a)))*
      ‖diagonalVec Q t a‖  :=  by
  have he:t.val i= !s.val i := by
    cases hs:s.val i <;> cases ht:t.val i <;> simp_all
  have ht:Q.P i (!s.val i) a (diagonalVec Q t a)=diagonalVec Q t a := by
    rw [←he]
    exact Q.event_range t.val (constant a) i Q.psi
  calc
    _ = |⟪Q.P i (!s.val i) a (diagonalVec Q s a),diagonalVec Q t a⟫_ℝ| := by
      rw [Q.sym,ht]
    _  ≤  ‖Q.P i (!s.val i) a (diagonalVec Q s a)‖*‖diagonalVec Q t a‖ := 
      abs_real_inner_le_norm _ _
    _  ≤  _  := mul_le_mul_of_nonneg_right (alt_projection_bound Q s a i) (norm_nonneg _)

lemma M_ge_one (m:ℕ):1 ≤ M m := by
  unfold M half
  exact_mod_cast (show 1 ≤ 2^(2*m+1-1) from Nat.one_le_pow' _ 1)

lemma pair_overlap_bound (hm:0 < m)(s t:EvenInput (2*m+1))(hst:s≠t):
    (∑ a:Fin k,|⟪diagonalVec Q s a,diagonalVec Q t a⟫_ℝ|) ≤ 
      2*M m*Real.sqrt (err Q.behavior) := by
  have hn:s.val≠t.val := fun h => hst (Subtype.ext h)
  have hne:∃ i:Fin (2*m+1),s.val i≠t.val i := by
    by_contra h
    push Not at h
    exact hn (funext h)
  obtain ⟨i,hi⟩ := hne
  let d:Fin k → ℝ := fun a => dissent Q.behavior s.val a i
  let o:Fin k → ℝ := fun a => Q.prob (flip i s.val) (constant a)
  let u:Fin k → ℝ := fun a => ‖diagonalVec Q t a‖
  have hd:∀ a,0 ≤ d a := fun a => dissent_nonneg Q.behavior _ _ _
  have ho:∀ a,0 ≤ o a := fun a => sq_nonneg _
  have hu:∀ a,0 ≤ u a := fun a => norm_nonneg _
  have hds:∑ a,d a ≤ M m*err Q.behavior := 
    sum_dissent_err hm Q.behavior s.val s.property i
  have hos:∑ a,o a ≤ M m*err Q.behavior := 
    sum_odd_diag_err Q.behavior (flip i s.val) (fun h => (even_flip i s.val).mp h s.property)
  have hus:∑ a,u a^2 ≤ 1 := diag_le_one (by omega) Q.behavior t.val
  have e := err_nonneg Q.behavior
  have h1 := root_product_bound d u (M m) (err Q.behavior) (M_ge_one m) e hd hu hds hus
  have h2 := root_product_bound o u (M m) (err Q.behavior) (M_ge_one m) e ho hu hos hus
  calc
    _  ≤  ∑ a:Fin k,(Real.sqrt (d a)+Real.sqrt (o a))*u a := 
      Finset.sum_le_sum (fun a ha => same_label_overlap Q s t a i hi)
    _ = (∑ a,Real.sqrt (d a)*u a)+(∑ a,Real.sqrt (o a)*u a) := by
      simp_rw [add_mul,Finset.sum_add_distrib]
    _  ≤  _  := by linarith

theorem actual_quantum_gap (hm:0 < m)(hk:0 < k):
    score Q.behavior ≤ ceiling m*(1-((ceiling m-1)/(ceiling m+coarseK m))^2)  := by
  have hG := gram_sum_bound Q.psi Q.unit (diagonalVec Q)
    (diagonalVec_inner Q) (different_label_orth Q) (err Q.behavior) (err_nonneg Q.behavior)
    (by intro s t hst
        rw [even_input_card (by omega : 0 < 2*m+1)]
        exact pair_overlap_bound Q hm s t hst)
  have hS:energy (diagonalVec Q) ≤ 1+coarseK m*Real.sqrt (err Q.behavior) := by
    rw [even_input_card (by omega : 0 < 2*m+1)] at hG
    exact hG
  exact positive_gap_from_gram hm (score Q.behavior) (err Q.behavior)
    (energy (diagonalVec Q)) (err_nonneg _) (odd_score_error hk _)
    (score_le_even_diag Q.behavior) hS

theorem actual_quantum_strict_ns (hm:0 < m)(hk:0 < k):
    score Q.behavior < ceiling m := 
  (actual_quantum_gap Q hm hk).trans_lt (explicit_ceiling_gap hm)

#print axioms actual_quantum_gap
#print axioms actual_quantum_strict_ns
end UnanimousNS
