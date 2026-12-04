module
public import UnanimousOdd

@[expose] public section
noncomputable section
namespace UnanimousNS
open scoped BigOperators
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

def constant {n k:ℕ}(a:Fin k):Word n k := fun _ => a
lemma constant_inj {n k:ℕ}(hn:0 < n):Function.Injective (@constant n k) := by
  intro a b h
  exact congrFun h ⟨0,hn⟩
lemma mask_constant {n k:ℕ}(a:Fin k):mask (constant (n := n) a) a=Finset.univ := by
  ext i;simp [mask,constant]

lemma diag_nonneg {n k:ℕ}(P:Behavior n k)(x:Input n):0 ≤ diag (P.prob x) := 
  Finset.sum_nonneg (fun a ha => P.nonneg x _)

lemma sum_subimage_le {A B:Type*}[Fintype B][DecidableEq B]
    (s:Finset A)(f:A → B)(hf:Set.InjOn f s)(p:B → ℝ)(hp:∀ b,0 ≤ p b):
    (∑ a∈s,p (f a)) ≤ ∑ b:B,p b := by
  calc
    _ = ∑ b∈s.image f,p b  := by symm;exact Finset.sum_image (fun a ha b hb h => hf ha hb h)
    _  ≤  _  := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b hb hb' => hp b)

lemma diag_le_one {n k:ℕ}(hn:0 < n)(P:Behavior n k)(x:Input n):diag (P.prob x) ≤ 1 := by
  unfold diag
  rw [←P.norm x]
  exact sum_subimage_le Finset.univ constant (constant_inj hn).injOn (P.prob x) (P.nonneg x)

lemma diag_sign {m k:ℕ}(a:Fin k):oddSign (constant (n := 2*m+1) a)=1 := by
  have hc:count (constant (n := 2*m+1) a) a=2*m+1 := by simp [count,mask_constant]
  rw [oddSign_major _ a (by rw [hc];omega),hc,Nat.sub_self,pow_zero]

lemma diss_sign {m k:ℕ}(hm:0 < m)(a b:Fin k)(h:a≠b)(i:Fin (2*m+1)):
    oddSign (Function.update (constant a) i b :OddWord m k)= -1 := by
  have hc:count (Function.update (constant (n := 2*m+1) a) i b) a=2*m := by
    unfold count
    rw [mask_update,ite_eq_right (Ne.symm h),mask_constant]
    simp
  rw [oddSign_major _ a (by rw [hc];omega),hc,show 2*m+1-2*m=1 by omega,pow_one]

def badAt {m k:ℕ}(P:Behavior (2*m+1) k)(x:Input (2*m+1))(s:ℝ):ℝ := 
  ∑ z,if oddSign z=s then P.prob x z else 0
lemma badAt_nonneg {m k:ℕ}(P:Behavior (2*m+1) k)(x:Input (2*m+1))(s:ℝ):0 ≤ badAt P x s := by
  unfold badAt
  apply Finset.sum_nonneg
  intro z hz
  split_ifs;exact P.nonneg _ _;norm_num

lemma errPlus_average {m k:ℕ}(P:Behavior (2*m+1) k):
    M m*errPlus P=∑ x∈evenSet (2*m+1),badAt P x (-1) := by
  unfold M errPlus avgPlus badAt
  rw [Finset.mul_sum]
  have hM:(half (2*m+1):ℝ)≠0 := by exact_mod_cast (show half (2*m+1)≠0 by unfold half;positivity)
  have he(z:OddWord m k):
      (half (2*m+1):ℝ)*(if oddSign z= -1 then
        (∑ x∈evenSet (2*m+1),P.prob x z)/(half (2*m+1):ℝ) else 0)=
      ∑ x∈evenSet (2*m+1),if oddSign z= -1 then P.prob x z else 0 := by
    by_cases hs:oddSign z= -1
    · rw [ite_eq_left hs];simp only [hs,ite_true];field_simp
    · simp [hs]
  simp only [he]
  rw [Finset.sum_comm]

lemma errMinus_average {m k:ℕ}(P:Behavior (2*m+1) k):
    M m*errMinus P=∑ x∈oddSet (2*m+1),badAt P x 1 := by
  unfold M errMinus avgMinus badAt
  rw [Finset.mul_sum]
  have hM:(half (2*m+1):ℝ)≠0 := by exact_mod_cast (show half (2*m+1)≠0 by unfold half;positivity)
  have he(z:OddWord m k):
      (half (2*m+1):ℝ)*(if oddSign z=1 then
        (∑ x∈oddSet (2*m+1),P.prob x z)/(half (2*m+1):ℝ) else 0)=
      ∑ x∈oddSet (2*m+1),if oddSign z=1 then P.prob x z else 0 := by
    by_cases hs:oddSign z=1
    · rw [ite_eq_left hs];simp only [hs,ite_true];field_simp
    · simp [hs]
  simp only [he]
  rw [Finset.sum_comm]

lemma errPlus_nonneg {m k:ℕ}(P:Behavior (2*m+1) k):0 ≤ errPlus P := by
  unfold errPlus
  apply Finset.sum_nonneg
  intro z hz
  split_ifs;exact avgPlus_nonneg P z;norm_num
lemma errMinus_nonneg {m k:ℕ}(P:Behavior (2*m+1) k):0 ≤ errMinus P := by
  unfold errMinus
  apply Finset.sum_nonneg
  intro z hz
  split_ifs;exact avgMinus_nonneg P z;norm_num

lemma bad_even {m k:ℕ}(P:Behavior (2*m+1) k)(x:Input (2*m+1))(hx:even x):
    badAt P x (-1) ≤ M m*err P := by
  calc
    _  ≤  ∑ y∈evenSet (2*m+1),badAt P y (-1) := 
      Finset.single_le_sum (fun y hy => badAt_nonneg P y (-1)) ((even_set_mem x).mpr hx)
    _ = M m*errPlus P := (errPlus_average P).symm
    _  ≤  _  := mul_le_mul_of_nonneg_left (by unfold err;linarith [errMinus_nonneg P]) (M_pos m).le
lemma bad_odd {m k:ℕ}(P:Behavior (2*m+1) k)(x:Input (2*m+1))(hx:¬even x):
    badAt P x 1 ≤ M m*err P := by
  calc
    _  ≤  ∑ y∈oddSet (2*m+1),badAt P y 1 := 
      Finset.single_le_sum (fun y hy => badAt_nonneg P y 1) ((odd_set_mem x).mpr hx)
    _ = M m*errMinus P := (errMinus_average P).symm
    _  ≤  _  := mul_le_mul_of_nonneg_left (by unfold err;linarith [errPlus_nonneg P]) (M_pos m).le

def dissent {m k:ℕ}(P:Behavior (2*m+1) k)(x:Input (2*m+1))(a:Fin k)(i:Fin (2*m+1)):ℝ := 
  ∑ b∈Finset.univ.erase a,P.prob x (Function.update (constant a) i b)

lemma dissent_nonneg {m k:ℕ}(P:Behavior (2*m+1) k)(x:Input (2*m+1))(a:Fin k)(i:Fin (2*m+1)):
    0 ≤ dissent P x a i := Finset.sum_nonneg (fun b hb => P.nonneg x _)

lemma dissent_inj {m k:ℕ}(hm:0 < m)(i:Fin (2*m+1)):
    Function.Injective (fun p:Fin k×Fin k => (Function.update (constant p.1) i p.2 : OddWord m k)) := by
  intro p q h
  have he:∃ j:Fin (2*m+1),j≠i:=Fintype.exists_ne_of_one_lt_card
    (by simp;omega) i
  obtain ⟨j,hj⟩ := he
  apply Prod.ext
  · have hi := congrFun h j
    simpa [Function.update_of_ne hj,constant] using hi
  · simpa using congrFun h i

lemma sum_dissent_bad {m k:ℕ}(hm:0 < m)(P:Behavior (2*m+1) k)(x:Input (2*m+1))
    (i:Fin (2*m+1)):
    ∑ a:Fin k,dissent P x a i ≤ badAt P x (-1) := by
  classical
  let s:Finset (Fin k×Fin k) := Finset.univ.filter (fun p => p.1≠p.2)
  let f:Fin k×Fin k → OddWord m k := fun p => Function.update (constant p.1) i p.2
  let g:OddWord m k → ℝ := fun z => if oddSign z= -1 then P.prob x z else 0
  have he:(∑ a:Fin k,dissent P x a i)=∑ p∈s,g (f p) := by
    unfold dissent s
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a ha
    rw [←Finset.filter_ne',Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases h:a=b
    · simp [h]
    · have hs := diss_sign hm a b h i
      simp [h,Ne.symm h,g,f,hs]
  rw [he]
  exact sum_subimage_le s f (dissent_inj hm i).injOn g
    (fun z => by unfold g;split_ifs;exact P.nonneg _ _;norm_num)

lemma sum_diagonal_bad {m k:ℕ}(P:Behavior (2*m+1) k)(x:Input (2*m+1)):
    diag (P.prob x) ≤ badAt P x 1 := by
  unfold diag badAt
  have he:(∑ a:Fin k,P.prob x (constant a))=
      ∑ a:Fin k,(if oddSign (constant (n := 2*m+1) a)=1 then P.prob x (constant a) else 0) := by
    simp [diag_sign]
  change (∑ a:Fin k,P.prob x (constant a)) ≤ _
  rw [he]
  exact sum_subimage_le Finset.univ (@constant (2*m+1) k) (constant_inj (by omega)).injOn
    (fun z => if oddSign z=1 then P.prob x z else 0) (fun z => by split_ifs;exact P.nonneg _ _;norm_num)

lemma sum_dissent_err {m k:ℕ}(hm:0 < m)(P:Behavior (2*m+1) k)(x:Input (2*m+1))
    (hx:even x)(i:Fin (2*m+1)):
    ∑ a:Fin k,dissent P x a i ≤ M m*err P := 
  (sum_dissent_bad hm P x i).trans (bad_even P x hx)
lemma sum_odd_diag_err {m k:ℕ}(P:Behavior (2*m+1) k)(x:Input (2*m+1))(hx:¬even x):
    diag (P.prob x) ≤ M m*err P := (sum_diagonal_bad P x).trans (bad_odd P x hx)

abbrev EvenInput (n:ℕ) := {x:Input n // even x}
lemma even_input_card {n:ℕ}(hn:0 < n):Fintype.card (EvenInput n)=half n := by
  rw [Fintype.card_subtype]
  exact (parity_card hn).1

lemma score_le_even_diag {n k:ℕ}(P:Behavior n k):
    score P ≤ ∑ s:EvenInput n,diag (P.prob s.val) := by
  classical
  have he:score P=(∑ x∈evenSet n,diag (P.prob x))-
      ∑ x∈oddSet n,diag (P.prob x) := by
    unfold score evenSet oddSet
    rw [Finset.sum_filter,Finset.sum_filter,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h:even x <;> simp [h]
  rw [he]
  have hn:0 ≤ ∑ x∈oddSet n,diag (P.prob x) := 
    Finset.sum_nonneg (fun x hx => diag_nonneg P x)
  have hh:(∑ s:EvenInput n,diag (P.prob s.val))=
      ∑ s∈evenSet n,diag (P.prob s) := by
    exact (Finset.sum_subtype (evenSet n) (even_set_mem) (fun s => diag (P.prob s))).symm
  rw [hh]
  linarith

#print axioms sum_dissent_err
#print axioms sum_odd_diag_err
end UnanimousNS
