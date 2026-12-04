module
public import UnanimousNSCore
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset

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

def mask {n k:ℕ}(z:Word n k)(a:Fin k):Finset (Fin n) := 
  Finset.univ.filter (fun i => z i=a)
def count {n k:ℕ}(z:Word n k)(a:Fin k):ℕ := (mask z a).card

lemma mask_mem {n k:ℕ}(z:Word n k)(a:Fin k)(i:Fin n):i∈mask z a↔z i=a := by simp [mask]

lemma mask_disjoint {n k:ℕ}(z:Word n k){a b:Fin k}(h:a≠b):
    Disjoint (mask z a) (mask z b) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact h (((mask_mem z a i).mp hi).symm.trans ((mask_mem z b i).mp hj))

lemma count_pair_le {n k:ℕ}(z:Word n k){a b:Fin k}(h:a≠b):
    count z a+count z b ≤ n := by
  rw [count,count,←Finset.card_union_of_disjoint (mask_disjoint z h)]
  simpa using (Finset.card_le_univ (mask z a∪mask z b))

lemma count_total {n k:ℕ}(z:Word n k):∑ a:Fin k,count z a=n := by
  classical
  symm
  simpa only [count,mask,Finset.card_univ,Fintype.card_fin] using
    (Finset.card_eq_sum_card_fiberwise (f := z) (s := Finset.univ)
      (t := Finset.univ) (by intro i hi;simp))

lemma mask_erase_update {n k:ℕ}(z:Word n k)(a b:Fin k)(i:Fin n):
    (mask (Function.update z i b) a).erase i=(mask z a).erase i := by
  ext j
  by_cases h:j=i
  · subst j;simp
  · simp [mask,Function.update_of_ne h,h]

lemma mask_update {n k:ℕ}(z:Word n k)(a b:Fin k)(i:Fin n):
    mask (Function.update z i b) a=if b=a then insert i ((mask z a).erase i)
      else (mask z a).erase i  :=  by
  ext j
  by_cases h:j=i
  · subst j
    by_cases he:b=a <;> simp [mask,he]
  · by_cases he:b=a <;> simp [mask,he,h,Function.update_of_ne h]

def patternSum {n k:ℕ}(W:Word n k → ℝ)(a:Fin k)(s:Finset (Fin n)):ℝ := 
  ∑ z,if mask z a=s then W z else 0

lemma erase_pattern_cases {n:ℕ}(s S:Finset (Fin n))(i:Fin n)(hi:i∉S):
    s.erase i=S↔s=S∨s=insert i S  :=  by
  constructor
  · intro h
    by_cases hm:i∈s
    · right
      rw [←h,Finset.insert_erase hm]
    · left
      simpa [Finset.erase_eq_of_notMem hm] using h
  · rintro (rfl|rfl)
    · exact Finset.erase_eq_of_notMem hi
    · simp [hi]

lemma pattern_adjacent {n k:ℕ}(hk:0 < k)(W:Word n k → ℝ)(hW:Vanish W)
    (a:Fin k)(S:Finset (Fin n))(i:Fin n)(hi:i∉S):
    patternSum W a S= -patternSum W a (insert i S)  :=  by
  let p:Word n k → Prop := fun z => (mask z a).erase i=S
  have hp:∀ z b,p (Function.update z i b)↔p z := by
    intro z b
    unfold p
    rw [mask_erase_update]
  have hzero := insensitive_vanish hk W hW i p hp
  have hs:(∑ z,if p z then W z else 0)=patternSum W a S+patternSum W a (insert i S) := by
    unfold patternSum
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    have he:p z↔mask z a=S∨mask z a=insert i S := erase_pattern_cases _ S i hi
    by_cases h1:mask z a=S
    · have h2:mask z a≠insert i S := by
        intro h
        have hh := h1.symm.trans h
        exact hi (hh.symm▸Finset.mem_insert_self _ _)
      rw [ite_eq_left (he.mpr (Or.inl h1)),ite_eq_left h1,ite_eq_right h2,add_zero]
    · by_cases h2:mask z a=insert i S
      · rw [ite_eq_left (he.mpr (Or.inr h2)),ite_eq_right h1,ite_eq_left h2,zero_add]
      · simp [he,h1,h2]
  rw [hs] at hzero
  linarith

lemma pattern_full {n k:ℕ}(W:Word n k → ℝ)(a:Fin k):
    patternSum W a Finset.univ=W (fun _ => a) := by
  classical
  have he(z:Word n k):mask z a=Finset.univ↔z=(fun _ => a) := by
    constructor
    · intro h
      funext i
      apply (mask_mem z a i).mp
      rw [h]
      exact Finset.mem_univ _
    · rintro rfl
      simp [mask]
  unfold patternSum
  simp_rw [he]
  rw [Finset.sum_eq_single (fun _ => a)]
  · simp
  · intro z hz hne;simp [hne]
  · simp

lemma pattern_complement {n k:ℕ}(hk:0 < k)(W:Word n k → ℝ)(hW:Vanish W)(a:Fin k)
    (T:Finset (Fin n)):
    patternSum W a Tᶜ=(-1:ℝ)^T.card*W (fun _ => a) := by
  induction T using Finset.induction_on with
  | empty => simp [pattern_full]
  | @insert i T hi ih => 
    have hn:i∉(insert i T)ᶜ := by simp
    have he:insert i (insert i T)ᶜ=Tᶜ := by
      ext j
      by_cases h:j=i <;> simp [h,hi]
    rw [pattern_adjacent hk W hW a _ i hn,he,ih,Finset.card_insert_of_notMem hi,pow_succ]
    ring

lemma pattern_exact {n k:ℕ}(hk:0 < k)(W:Word n k → ℝ)(hW:Vanish W)(a:Fin k)
    (S:Finset (Fin n)):
    patternSum W a S=(-1:ℝ)^(n-S.card)*W (fun _ => a) := by
  have h := pattern_complement hk W hW a Sᶜ
  simpa [Finset.card_compl] using h

lemma group_mask {n k:ℕ}(W:Word n k → ℝ)(a:Fin k)(f:Finset (Fin n) → ℝ):
    (∑ z,f (mask z a)*W z)=∑ S,f S*patternSum W a S := by
  classical
  unfold patternSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  symm
  rw [Finset.sum_eq_single (mask z a)]
  · simp
  · intro S hS hne
    simp [Ne.symm hne]
  · simp

def majorWeight (n:ℕ)(S:Finset (Fin n)):ℝ := 
  if n < 2*S.card then 1 else if n=2*S.card then 1/2 else 0

def subsetSign (n:ℕ)(S:Finset (Fin n)):ℝ := (-1:ℝ)^(n-S.card)

lemma subsetSign_sq (n:ℕ)(S:Finset (Fin n)):subsetSign n S*subsetSign n S=1 := by
  unfold subsetSign
  rw [←mul_pow]
  norm_num

lemma subsetSign_abs (n:ℕ)(S:Finset (Fin n)):|subsetSign n S|=1 := by
  unfold subsetSign
  rw [abs_pow]
  norm_num

lemma weight_nonneg (n:ℕ)(S:Finset (Fin n)):0 ≤ majorWeight n S := by
  unfold majorWeight
  split_ifs <;> norm_num

def complementEquiv (n:ℕ):Finset (Fin n)≃Finset (Fin n) := 
  ⟨fun S => Sᶜ,fun S => Sᶜ,by intro S;simp,by intro S;simp⟩

lemma weight_complement (n:ℕ)(S:Finset (Fin n)):
    majorWeight n S+majorWeight n Sᶜ=1  :=  by
  have hc:S.card+(Sᶜ).card=n := by simpa using (Finset.card_add_card_compl S)
  unfold majorWeight
  split_ifs <;> (first | omega | norm_num)

lemma weight_sum {n:ℕ}(hn:0 < n):∑ S:Finset (Fin n),majorWeight n S=(half n:ℝ) := by
  have he:(∑ S:Finset (Fin n),majorWeight n Sᶜ)=∑ S:Finset (Fin n),majorWeight n S := by
    symm
    apply Fintype.sum_equiv (complementEquiv n) _ _
    intro S
    simp [complementEquiv]
  have h:(∑ S:Finset (Fin n),majorWeight n S)+(∑ S:Finset (Fin n),majorWeight n Sᶜ)=
      (2:ℝ)^n := by
    rw [←Finset.sum_add_distrib]
    simp_rw [weight_complement]
    simp [Fintype.card_finset,Nat.cast_pow]
  rw [he] at h
  have hh:(2:ℝ)^n=2*(half n:ℝ) := by
    unfold half
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    conv_lhs => rw [show n=(n-1)+1 by omega,pow_succ]
    ring
  linarith

def majorSign {n k:ℕ}(z:Word n k):ℝ := 
  ∑ a:Fin k,majorWeight n (mask z a)*subsetSign n (mask z a)

lemma weights_label_sum_le {n k:ℕ}(hn:0 < n)(z:Word n k):
    ∑ a:Fin k,majorWeight n (mask z a) ≤ 1 := by
  classical
  by_cases h:∃ a:Fin k,n < 2*count z a
  · obtain ⟨a,ha⟩ := h
    rw [Finset.sum_eq_single a]
    · simp [majorWeight,count] at ha ⊢
      simp [ha]
    · intro b hb hba
      have hle := count_pair_le z (Ne.symm hba)
      have hlt:2*count z b < n := by omega
      unfold majorWeight
      change (if n < 2*count z b then (1:ℝ) else if n=2*count z b then 1/2 else 0)=0
      simp [show ¬n < 2*count z b by omega,show n≠2*count z b by omega]
    · simp
  · push Not at h
    have hnR:(0:ℝ) < n := by exact_mod_cast hn
    calc
      _  ≤  ∑ a:Fin k,(count z a:ℝ)/(n:ℝ)  := by
        apply Finset.sum_le_sum
        intro a ha
        change majorWeight n (mask z a) ≤ _
        unfold majorWeight
        change (if n < 2*count z a then (1:ℝ) else if n=2*count z a then 1/2 else 0) ≤ _
        rw [ite_eq_right (Nat.not_lt.mpr (h a))]
        by_cases he:n=2*count z a
        · rw [ite_eq_left he]
          have hc:(n:ℝ)=2*(count z a:ℝ) := by exact_mod_cast he
          apply (le_div_iff₀ hnR).mpr
          linarith
        · simp [he,div_nonneg]
      _ = 1  := by
        rw [←Finset.sum_div,←Nat.cast_sum,count_total]
        exact div_self hnR.ne'

lemma majorSign_bound {n k:ℕ}(hn:0 < n)(z:Word n k):|majorSign z| ≤ 1 := by
  unfold majorSign
  calc
    _  ≤  ∑ a:Fin k,|majorWeight n (mask z a)*subsetSign n (mask z a)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a:Fin k,majorWeight n (mask z a) := by
      simp_rw [abs_mul,subsetSign_abs,abs_of_nonneg (weight_nonneg _ _),mul_one]
    _  ≤  1  := weights_label_sum_le hn z

/-- Exact majority-pattern linear identity (including half-weight ties
for even party counts). -/
theorem major_pattern_identity {n k:ℕ}(hn:0 < n)(hk:0 < k)(W:Word n k → ℝ)(hW:Vanish W):
    ∑ z,majorSign z*W z=(half n:ℝ)*diag W := by
  unfold majorSign diag
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [group_mask W _ (fun S => majorWeight n S*subsetSign n S)]
  simp_rw [pattern_exact hk W hW]
  have hs(S:Finset (Fin n))(a:Fin k):
      (majorWeight n S*subsetSign n S)*((-1:ℝ)^(n-S.card)*W (fun _ => a))=
      majorWeight n S*W (fun _ => a) := by
    change (majorWeight n S*subsetSign n S)*(subsetSign n S*W (fun _ => a))=_
    rw [show (majorWeight n S*subsetSign n S)*(subsetSign n S*W (fun _ => a))=
        majorWeight n S*(subsetSign n S*subsetSign n S)*W (fun _ => a) by ring,
      subsetSign_sq,mul_one]
  simp_rw [hs,←Finset.sum_mul,weight_sum hn,Finset.mul_sum]

theorem universal_ns_upper_two {n k:ℕ}(hn:0 < n)(hk:0 < k)(P:Behavior n k):
    score P ≤ 2 := by
  rw [score_delta,←major_pattern_identity hn hk _ (delta_vanish P)]
  calc
    _  ≤  ∑ z:Word n k,|delta P z| := by
      apply Finset.sum_le_sum
      intro z hz
      calc
        _  ≤  |majorSign z*delta P z| := le_abs_self _
        _ = |majorSign z| * |delta P z| := abs_mul _ _
        _  ≤  |delta P z| := by nlinarith [majorSign_bound hn z,abs_nonneg (delta P z)]
    _  ≤  2  := delta_l1 hn P

#print axioms pattern_exact
#print axioms major_pattern_identity
#print axioms universal_ns_upper_two
end UnanimousNS
