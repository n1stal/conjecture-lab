module
public import EH1962P5SystemBase

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Topology Classical

def systemWitness (η : ℕ → Bool) (r m : ℕ) : Bool :=
  η (witnessIndex r m)

private theorem system_input {T : TreeCode} {η : ℕ → Bool}
    (he : EqSatisfied T η) (s : List ℕ) : η (inputIndex s) = T s := by
  apply bitInt_injective
  simpa [tagCoeff,tagRhs] using he (.input s)

private theorem system_root {T : TreeCode} {η : ℕ → Bool}
    (he : EqSatisfied T η) : T [] = true := by
  have h : bitInt (η (inputIndex [])) = 1 := by
    simpa [tagCoeff,tagRhs] using he .root
  rw [system_input he []] at h
  exact bitInt_eq_one.mp h

private theorem system_prefix {T : TreeCode} {η : ℕ → Bool}
    (he : EqSatisfied T η) {s : List ℕ} (hs : s ≠ []) :
    (∑ i : Fin s.length, bitInt (systemWitness η i.val (s.get i))) -
      bitInt (T s) + (∑ i : Fin s.length, bitInt (η (slackIndex s i.val))) =
        (s.length : ℤ) - 1 := by
  have h := he (.prefixEq s)
  simp only [tagCoeff,tagRhs,ite_eq_right hs,evalBits_add,evalBits_sum,evalBits_single,
    one_mul,neg_one_mul] at h
  rw [system_input he s] at h
  simpa only [systemWitness,sub_eq_add_neg] using h

private theorem system_even {T : TreeCode} {η : ℕ → Bool}
    (he : EqSatisfied T η) {k h : ℕ} (hm : MainAt k (2*h)) :
    η (2*h) = true := by
  have h' := he (.even k h)
  simpa [tagCoeff,tagRhs,hm] using h'

private theorem system_odd {T : TreeCode} {η : ℕ → Bool}
    (he : EqSatisfied T η) {k h : ℕ} (hm : MainAt k (2*h)) :
    bitInt (η (2*h+1)) +
      (∑ r ∈ (Finset.range k).filter (fun r => rowSlot r h),
        ∑ m ∈ Finset.range (k+1), bitInt (systemWitness η r m)) = 1 := by
  simpa [tagCoeff,tagRhs,hm,systemWitness] using he (.odd k h)

/-- The scalar equations enforce the exact alternating-main-pair row test. -/
theorem system_rowRules {T : TreeCode} {η : ℕ → Bool} (he : EqSatisfied T η) :
    RowRules η (systemWitness η) := by
  intro k h hm
  refine ⟨system_even he hm, ?_⟩
  have ho := system_odd he hm
  constructor
  · intro hf
    by_contra hnone
    have hz : (∑ r ∈ (Finset.range k).filter (fun r => rowSlot r h),
        ∑ m ∈ Finset.range (k+1), bitInt (systemWitness η r m)) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      apply Finset.sum_eq_zero
      intro m hm'
      obtain ⟨hrk, hrs⟩ := Finset.mem_filter.mp hr
      have hrlt := Finset.mem_range.mp hrk
      have hmlt := Finset.mem_range.mp hm'
      cases hval : systemWitness η r m
      · simp
      · exact False.elim (hnone ⟨r,hrlt,hrs,m,by omega,hval⟩)
    rw [hf,bitInt_false,hz] at ho
    norm_num at ho
  · rintro ⟨r,hr,hslot,m,hml,hy⟩
    have hmemm : m ∈ Finset.range (k+1) := Finset.mem_range.mpr (by omega)
    have hmemr : r ∈ (Finset.range k).filter (fun r => rowSlot r h) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr,hslot⟩
    have hinner : 1 ≤ ∑ i ∈ Finset.range (k+1),
        bitInt (systemWitness η r i) := by
      have hs := Finset.single_le_sum
        (f := fun i => bitInt (systemWitness η r i))
        (fun i _ => bitInt_nonneg _) hmemm
      simpa [hy] using hs
    have houter : (∑ i ∈ Finset.range (k+1), bitInt (systemWitness η r i)) ≤
        ∑ r' ∈ (Finset.range k).filter (fun r' => rowSlot r' h),
          ∑ i ∈ Finset.range (k+1), bitInt (systemWitness η r' i) :=
      Finset.single_le_sum
        (f := fun r' => ∑ i ∈ Finset.range (k+1), bitInt (systemWitness η r' i))
        (fun _ _ => Finset.sum_nonneg (fun _ _ => bitInt_nonneg _)) hmemr
    have hv : bitInt (η (2*h+1)) = 0 := by
      linarith [bitInt_nonneg (η (2*h+1))]
    exact bitInt_eq_zero.mp hv

/-- If every witness row contains a true bit, the prefix equations force
an actual infinite branch in the input code. No uniqueness premise on
witness rows is required for this implication. -/
theorem system_branch {T : TreeCode} {η : ℕ → Bool} (he : EqSatisfied T η)
    (hy : ∀ r : ℕ, ∃ m : ℕ, systemWitness η r m = true) :
    T ∈ illFounded := by
  choose f hf using hy
  refine ⟨f, ?_⟩
  intro n
  by_cases hn : n=0
  · subst n
    simpa [treePrefix] using system_root he
  let s := treePrefix f n
  have hslen : s.length=n := treePrefix_length f n
  have hsne : s≠[] := by
    intro hh
    rw [hh] at hslen
    simp at hslen
    omega
  have hpre := system_prefix he hsne
  have hyall : ∀ i : Fin s.length, systemWitness η i.val (s.get i) = true := by
    intro i
    have hget : s.get i = f i.val := by
      exact List.get_ofFn (fun j : Fin n => f j.val) i
    rw [hget]
    exact hf i.val
  have hsum : (∑ i : Fin s.length, bitInt (systemWitness η i.val (s.get i))) =
      (s.length : ℤ) := by
    calc
      _ = ∑ _i : Fin s.length, (1:ℤ) :=
        Finset.sum_congr rfl (fun i _ => by rw [hyall i,bitInt_true])
      _ = _ := by simp
  have hnon : 0 ≤ ∑ i : Fin s.length, bitInt (η (slackIndex s i.val)) :=
    Finset.sum_nonneg (fun _ _ => bitInt_nonneg _)
  have ht : T s=true := by
    cases hs : T s
    · rw [hs,bitInt_false,hsum] at hpre
      omega
    · rfl
  exact ht

/-! Construct the converse assignment from a genuine infinite branch. -/

def branchWitness (f : BaireCode) (r m : ℕ) : Bool :=
  decide (m=f r)

def prefixBit (f : BaireCode) (s : List ℕ) (i : Fin s.length) : Bool :=
  branchWitness f i.val (s.get i)

private theorem prefix_mismatch {T : TreeCode} {f : BaireCode}
    (hf : ∀ n, T (treePrefix f n)=true) {s : List ℕ} (hs : T s=false) :
    ∃ i : Fin s.length, prefixBit f s i=false := by
  by_contra hno
  have hall : ∀ i : Fin s.length, prefixBit f s i=true := by
    intro i
    cases h : prefixBit f s i
    · exact False.elim (hno ⟨i,h⟩)
    · rfl
  have heq : s=treePrefix f s.length := by
    calc
      s = List.ofFn (fun i : Fin s.length => s.get i) := (List.ofFn_get s).symm
      _ = treePrefix f s.length := by
        unfold treePrefix
        congr 1
        funext i
        simpa [prefixBit,branchWitness] using hall i
  rw [heq,hf] at hs
  contradiction

/-- For each prefix, the slack bits are complementary witness bits,
except that one known mismatch is removed when the input bit is false. -/
def prefixSlackBit (T : TreeCode) (f : BaireCode) (s : List ℕ)
    (i : Fin s.length) : Bool :=
  if T s then !(prefixBit f s i)
  else if h : ∃ u : Fin s.length, prefixBit f s u=false then
    if i=Classical.choose h then false else !(prefixBit f s i)
  else false

private theorem prefix_balance {T : TreeCode} {f : BaireCode}
    (hf : ∀ n, T (treePrefix f n)=true) (s : List ℕ) :
    (∑ i : Fin s.length, bitInt (prefixBit f s i)) -
      bitInt (T s) + (∑ i : Fin s.length, bitInt (prefixSlackBit T f s i)) =
        (s.length : ℤ)-1 := by
  cases ht : T s
  · have hm := prefix_mismatch hf ht
    let u := Classical.choose hm
    have hu : prefixBit f s u=false := Classical.choose_spec hm
    have hpair : ∀ i : Fin s.length,
        bitInt (prefixBit f s i) + bitInt (prefixSlackBit T f s i) =
          1 - (if i=u then 1 else 0) := by
      intro i
      by_cases hi : i=u
      · subst i
        simp [prefixSlackBit,ht,hm,u,hu]
      · cases hb : prefixBit f s i <;> simp [prefixSlackBit,ht,hm,u,hi,hb]
    have hsum : (∑ i : Fin s.length, bitInt (prefixBit f s i)) +
        (∑ i : Fin s.length, bitInt (prefixSlackBit T f s i)) =
          (s.length : ℤ)-1 := by
      rw [← Finset.sum_add_distrib]
      calc
        _ = ∑ i : Fin s.length, (1-(if i=u then 1 else 0):ℤ) :=
          Finset.sum_congr rfl (fun i _ => hpair i)
        _ = _ := by simp [Finset.sum_sub_distrib]
    simpa [ht] using hsum
  · have hpair : ∀ i : Fin s.length,
        bitInt (prefixBit f s i) + bitInt (prefixSlackBit T f s i)=1 := by
      intro i
      cases hb : prefixBit f s i <;> simp [prefixSlackBit,ht,hb]
    have hsum : (∑ i : Fin s.length, bitInt (prefixBit f s i)) +
        (∑ i : Fin s.length, bitInt (prefixSlackBit T f s i)) =
          (s.length : ℤ) := by
      rw [← Finset.sum_add_distrib]
      simp [hpair]
    simp only [bitInt_true]
    linarith

def branchAuxValue (T : TreeCode) (f : BaireCode) : P5Aux → Bool
  | .input s => T s
  | .witness r m => branchWitness f r m
  | .prefixSlack s i =>
    if hi : i<s.length then prefixSlackBit T f s ⟨i,hi⟩ else false

def branchMainValue (f : BaireCode) (k j : ℕ) : Bool :=
  if j % 2 = 0 then true
  else decide (¬ ∃ r<k, rowSlot r (j/2) ∧ ∃ m ≤ k, branchWitness f r m=true)

def branchSigning (T : TreeCode) (f : BaireCode) (j : ℕ) : Bool :=
  if h : ∃ v : P5Aux, auxIndex v=j then
    branchAuxValue T f (Classical.choose h)
  else if h : ∃ k, MainAt k j then
    branchMainValue f (Classical.choose h) j
  else false

private theorem branchSigning_aux (T : TreeCode) (f : BaireCode) (v : P5Aux) :
    branchSigning T f (auxIndex v)=branchAuxValue T f v := by
  let h : ∃ u : P5Aux, auxIndex u=auxIndex v := ⟨v,rfl⟩
  have heq : Classical.choose h=v := auxIndex_injective (Classical.choose_spec h)
  rw [branchSigning,dite_eq_left h,heq]

private theorem branchSigning_main (T : TreeCode) (f : BaireCode) {k j : ℕ}
    (hm : MainAt k j) :
    branchSigning T f j = branchMainValue f k j := by
  have hn : ¬ ∃ v : P5Aux, auxIndex v=j := by
    rintro ⟨v,rfl⟩
    exact auxIndex_not_main v k hm
  let h : ∃ l, MainAt l j := ⟨k,hm⟩
  have hchoose : Classical.choose h=k := main_disjoint (Classical.choose_spec h) hm
  rw [branchSigning,dite_eq_right hn,dite_eq_left h,hchoose]

private theorem branchSigning_input (T : TreeCode) (f : BaireCode) (s : List ℕ) :
    branchSigning T f (inputIndex s)=T s :=
  branchSigning_aux T f (.input s)

private theorem branchSigning_witness (T : TreeCode) (f : BaireCode) (r m : ℕ) :
    systemWitness (branchSigning T f) r m=branchWitness f r m :=
  branchSigning_aux T f (.witness r m)

private theorem branchSigning_slack (T : TreeCode) (f : BaireCode) (s : List ℕ)
    (i : Fin s.length) :
    branchSigning T f (slackIndex s i.val)=prefixSlackBit T f s i := by
  simpa [slackIndex,branchAuxValue,i.isLt] using branchSigning_aux T f (.prefixSlack s i.val)

private theorem branchSigning_even (T : TreeCode) (f : BaireCode)
    {k h : ℕ} (hm : MainAt k (2*h)) :
    branchSigning T f (2*h)=true := by
  rw [branchSigning_main T f hm]
  simp [branchMainValue,show (2*h)%2=0 by omega]

private theorem branchSigning_odd (T : TreeCode) (f : BaireCode)
    {k h : ℕ} (hm : MainAt k (2*h)) :
    branchSigning T f (2*h+1) =
      decide (¬ ∃ r<k,rowSlot r h ∧ ∃ m ≤ k,branchWitness f r m=true) := by
  rw [branchSigning_main T f ((main_pair_iff k h).mp hm)]
  simp [branchMainValue,show (2*h+1)/2=h by omega]

private theorem branch_row_sum (f : BaireCode) (r k : ℕ) :
    (∑ m ∈ Finset.range (k+1), bitInt (branchWitness f r m)) =
      (if f r ≤ k then 1 else 0) := by
  by_cases h : f r ≤ k
  · rw [ite_eq_left h,Finset.sum_eq_single (f r)]
    · simp [branchWitness]
    · intro m _ hm
      simp [branchWitness,hm,bitInt]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro m hm
    have hml := Finset.mem_range.mp hm
    have hn : m≠f r := by omega
    simp [branchWitness,hn,bitInt]

private theorem branch_double_sum (f : BaireCode) (k h : ℕ) :
    (∑ r ∈ (Finset.range k).filter (fun r => rowSlot r h),
      ∑ m ∈ Finset.range (k+1), bitInt (branchWitness f r m)) =
      (if ∃ r<k,rowSlot r h ∧ f r ≤ k then 1 else 0) := by
  simp only [branch_row_sum]
  by_cases he : ∃ r<k,rowSlot r h ∧ f r ≤ k
  · obtain ⟨r,hr,hs,hf⟩ := he
    have hmem : r ∈ (Finset.range k).filter (fun r => rowSlot r h) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr,hs⟩
    rw [ite_eq_left ⟨r,hr,hs,hf⟩,Finset.sum_eq_single r]
    · simp [hf]
    · intro u hu hne
      exact False.elim (hne (rowSlot_unique (Finset.mem_filter.mp hu).2 hs))
    · intro hnot
      exact False.elim (hnot hmem)
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro r hr
    obtain ⟨hrk,hrs⟩ := Finset.mem_filter.mp hr
    have hn : ¬ f r ≤ k := fun hle => he ⟨r,Finset.mem_range.mp hrk,hrs,hle⟩
    simp [hn]

private theorem branch_selection_iff (f : BaireCode) (k h : ℕ) :
    (∃ r<k,rowSlot r h ∧ ∃ m ≤ k,branchWitness f r m=true) ↔
      (∃ r<k,rowSlot r h ∧ f r ≤ k) := by
  constructor
  · rintro ⟨r,hr,hs,m,hm,hv⟩
    have he : m=f r := by simpa [branchWitness] using hv
    exact ⟨r,hr,hs,he ▸ hm⟩
  · rintro ⟨r,hr,hs,hf⟩
    exact ⟨r,hr,hs,f r,hf,by simp [branchWitness]⟩

/-- Every genuine branch supplies all hidden input, witness and slack
bits and all main pair bits, satisfying every finite constraint. -/
theorem branchSigning_satisfies (T : TreeCode) (f : BaireCode)
    (hf : ∀ n, T (treePrefix f n)=true) :
    EqSatisfied T (branchSigning T f) := by
  intro e
  cases e with
  | root =>
    have hroot : T []=true := by simpa [treePrefix] using hf 0
    simp [tagCoeff,tagRhs,branchSigning_input,hroot]
  | input s =>
    simp [tagCoeff,tagRhs,branchSigning_input]
  | prefixEq s =>
    by_cases hs : s=[]
    · simp [tagCoeff,tagRhs,hs]
    · have hpre := prefix_balance hf s
      have hw : ∀ r m, branchSigning T f (witnessIndex r m) = branchWitness f r m :=
        branchSigning_witness T f
      simpa only [tagCoeff,tagRhs,ite_eq_right hs,evalBits_add,evalBits_sum,evalBits_single,
        one_mul,neg_one_mul,branchSigning_input,branchSigning_slack,hw,prefixBit,
        sub_eq_add_neg] using hpre
  | even k h =>
    by_cases hm : MainAt k (2*h)
    · simp [tagCoeff,tagRhs,hm,branchSigning_even T f hm]
    · simp [tagCoeff,tagRhs,hm]
  | odd k h =>
    by_cases hm : MainAt k (2*h)
    · simp only [tagCoeff,tagRhs,ite_eq_left hm,evalBits_add,evalBits_sum,
        evalBits_single,one_mul,branchSigning_odd T f hm]
      have hw : ∀ r m, branchSigning T f (witnessIndex r m) = branchWitness f r m :=
        branchSigning_witness T f
      simp only [hw,branch_double_sum,branch_selection_iff]
      by_cases he : ∃ r<k,rowSlot r h ∧ f r ≤ k
      · simp [he,bitInt]
      · simp [he,bitInt]
    · simp [tagCoeff,tagRhs,hm]

theorem system_exists_iff_illFounded (T : TreeCode) :
    (∃ η : ℕ → Bool, EqSatisfied T η ∧
      Tendsto (weightedMean η) atTop (𝓝 0)) ↔ T ∈ illFounded := by
  constructor
  · rintro ⟨η,he,hw⟩
    have hr := system_rowRules he
    exact system_branch he ((weightedMean_zero_iff_rows hr).mp hw)
  · rintro ⟨f,hf⟩
    let η := branchSigning T f
    have he : EqSatisfied T η := branchSigning_satisfies T f hf
    have hr := system_rowRules he
    refine ⟨η,he,(weightedMean_zero_iff_rows hr).mpr ?_⟩
    intro r
    refine ⟨f r, ?_⟩
    simp [η,branchSigning_witness,branchWitness]

end ErdosHanani1962
