module
public import UnanimousTernaryWeights
public import UnanimousErrors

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

def posPart (x:ℝ):ℝ := max x 0
def negPart (x:ℝ):ℝ := max (-x) 0
lemma posPart_nonneg (x:ℝ):0 ≤ posPart x := le_max_right _ _
lemma negPart_nonneg (x:ℝ):0 ≤ negPart x := le_max_right _ _
lemma pos_neg_diff (x:ℝ):posPart x-negPart x=x := by
  unfold posPart negPart
  by_cases h:0 ≤ x
  · rw [max_eq_left h,max_eq_right (by linarith),sub_zero]
  · rw [max_eq_right (by linarith),max_eq_left (by linarith)]
    ring

def posMass {n k:ℕ}(W:Word n k → ℝ):ℝ := ∑ z,posPart (W z)

lemma whole_vanish {n k:ℕ}(hn:0 < n)(hk:0 < k)(W:Word n k → ℝ)(hW:Vanish W):
    ∑ z,W z=0 := by
  have h := insensitive_vanish hk W hW (⟨0,hn⟩:Fin n) (fun _ => True)
    (by intro z a;trivial)
  simpa using h

lemma negMass_eq {n k:ℕ}(hn:0 < n)(hk:0 < k)(W:Word n k → ℝ)(hW:Vanish W):
    ∑ z,negPart (W z)=posMass W := by
  have h := whole_vanish hn hk W hW
  have hz:(∑ z,posPart (W z))-(∑ z,negPart (W z))=0 := by
    rw [←Finset.sum_sub_distrib]
    simpa only [pos_neg_diff] using h
  unfold posMass
  linarith

lemma posMass_pos {n k:ℕ}(W:Word n k → ℝ)(h:∃ z,0 < W z):0 < posMass W := by
  obtain ⟨z,hz⟩ := h
  have hp:0 < posPart (W z) := lt_of_lt_of_le hz (le_max_left _ _)
  exact hp.trans_le (Finset.single_le_sum (fun z hz => posPart_nonneg _) (Finset.mem_univ z))

/-- Construct a genuine full NS behavior by using the normalized
positive signed array at all even inputs, negative part at odd inputs. -/
def signedBehavior {n k:ℕ}(hn:0 < n)(hk:0 < k)(W:Word n k → ℝ)(hW:Vanish W)
    (hpos:∃ z,0 < W z):Behavior n k where
  prob x z := (if even x then posPart (W z) else negPart (W z))/posMass W
  nonneg x z := by
    apply div_nonneg
    · split_ifs;exact posPart_nonneg _;exact negPart_nonneg _
    · exact (posMass_pos W hpos).le
  norm x := by
    rw [←Finset.sum_div]
    by_cases h:even x
    · simp only [ite_eq_left h]
      exact div_self (posMass_pos W hpos).ne'
    · simp only [ite_eq_right h,negMass_eq hn hk W hW]
      exact div_self (posMass_pos W hpos).ne'
  ns i x z := by
    have h := hW i z
    have hz:(∑ a:Fin k,posPart (W (Function.update z i a)))-
        (∑ a:Fin k,negPart (W (Function.update z i a)))=0 := by
      rw [←Finset.sum_sub_distrib]
      simpa only [pos_neg_diff] using h
    have hs:(∑ a:Fin k,posPart (W (Function.update z i a)))=
        ∑ a:Fin k,negPart (W (Function.update z i a)) := by linarith
    rw [←Finset.sum_div,←Finset.sum_div]
    by_cases he:even x
    · have ho:¬even (flip i x) := fun h => (even_flip i x).mp h he
      simp only [ite_eq_left he,ite_eq_right ho,hs]
    · have hh :=  (even_flip i x).mpr he
      simp only [ite_eq_right he,ite_eq_left hh,hs]

lemma signed_avgPlus {n k:ℕ}(hn:0 < n)(hk:0 < k)(W:Word n k → ℝ)(hW:Vanish W)
    (hpos:∃ z,0 < W z)(z:Word n k):
    avgPlus (signedBehavior hn hk W hW hpos) z=posPart (W z)/posMass W := by
  unfold avgPlus
  have hs:(∑ x∈evenSet n,(signedBehavior hn hk W hW hpos).prob x z)=
      ∑ x∈evenSet n,posPart (W z)/posMass W := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [signedBehavior,(even_set_mem x).mp hx]
  rw [hs,Finset.sum_const,(parity_card hn).1,nsmul_eq_mul]
  have hM:(half n:ℝ)≠0 := by exact_mod_cast (show half n≠0 by unfold half;positivity)
  field_simp

lemma signed_avgMinus {n k:ℕ}(hn:0 < n)(hk:0 < k)(W:Word n k → ℝ)(hW:Vanish W)
    (hpos:∃ z,0 < W z)(z:Word n k):
    avgMinus (signedBehavior hn hk W hW hpos) z=negPart (W z)/posMass W := by
  unfold avgMinus
  have hs:(∑ x∈oddSet n,(signedBehavior hn hk W hW hpos).prob x z)=
      ∑ x∈oddSet n,negPart (W z)/posMass W := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [signedBehavior,(odd_set_mem x).mp hx]
  rw [hs,Finset.sum_const,(parity_card hn).2,nsmul_eq_mul]
  have hM:(half n:ℝ)≠0 := by exact_mod_cast (show half n≠0 by unfold half;positivity)
  field_simp

theorem signed_attains {m k:ℕ}(hk:0 < k)(W:OddWord m k → ℝ)(hW:Vanish W)
    (hpos:∃ z,0 < W z)(hsign:∀ z,0 ≤ oddSign z*W z):
    score (signedBehavior (by omega) hk W hW hpos)=ceiling m  :=  by
  let P := signedBehavior (by omega : 0 < 2*m+1) hk W hW hpos
  have he:errPlus P=0 := by
    unfold errPlus
    apply Finset.sum_eq_zero
    intro z hz
    by_cases h:oddSign z= -1
    · rw [ite_eq_left h,signed_avgPlus]
      have hh := hsign z
      rw [h] at hh
      have hz':W z ≤ 0 := by linarith
      simp [posPart,max_eq_right hz']
    · simp [h]
  have ho:errMinus P=0 := by
    unfold errMinus
    apply Finset.sum_eq_zero
    intro z hz
    by_cases h:oddSign z=1
    · rw [ite_eq_left h,signed_avgMinus]
      have hh := hsign z
      rw [h] at hh
      have hz':0 ≤ W z := by linarith
      simp [negPart,max_eq_right (show -W z ≤ 0 by linarith)]
    · simp [h]
  rw [odd_score_error hk]
  change ceiling m*(1-err P)=_
  unfold err
  rw [he,ho,add_zero,sub_zero,mul_one]

theorem ternary_attains {m:ℕ}(hm:0 < m):
    ∃ P:Behavior (2*m+1) 3,score P=ceiling m := by
  let W := ternaryRaw m
  have hw := ternaryRaw_vanish hm
  have hp:∃ z,0 < W z := ⟨fun _ => 0,ternaryRaw_diag_pos m hm⟩
  exact ⟨signedBehavior (by omega) (by decide) W hw hp,
    signed_attains (by decide) W hw hp (ternaryRaw_sign m)⟩

/-- A finite output alphabet can be enlarged by zero probability
padding; the underlying physical joint probabilities are unchanged. -/
def embedWord {n k l:ℕ}(h:k ≤ l)(z:Word n k):Word n l := 
  fun i => Fin.castLE h (z i)

lemma embedWord_inj {n k l:ℕ}(h:k ≤ l):Function.Injective (embedWord (n := n) h) := by
  intro z w he
  funext i
  exact Fin.ext (congrArg (fun x:Fin l => x.val) (congrFun he i))

def padProbability {n k l:ℕ}(h:k ≤ l)(p:Word n k → ℝ)(z:Word n l):ℝ := 
  if hz:∀ i,(z i).val < k then p (fun i => ⟨(z i).val,hz i⟩) else 0

lemma padProbability_embed {n k l:ℕ}(h:k ≤ l)(p:Word n k → ℝ)(z:Word n k):
    padProbability h p (embedWord h z)=p z := by
  unfold padProbability
  have hz:∀ i,((embedWord h z) i).val < k := fun i => (z i).isLt
  rw [dite_eq_left hz]
  rfl

lemma pad_nonrange {n k l:ℕ}(h:k ≤ l)(p:Word n k → ℝ)(z:Word n l)
    (hz:z∉Set.range (embedWord (n := n) h)):padProbability h p z=0 := by
  unfold padProbability
  apply dite_eq_right
  intro hh
  apply hz
  exact ⟨fun i => ⟨(z i).val,hh i⟩,by funext i;apply Fin.ext;rfl⟩

lemma pad_sum {n k l:ℕ}(h:k ≤ l)(p:Word n k → ℝ):
    ∑ z:Word n l,padProbability h p z=∑ z:Word n k,p z := by
  classical
  let S:Finset (Word n l) := Finset.univ.image (embedWord (n := n) h)
  have he:(∑ z:Word n l,padProbability h p z)=∑ z∈S,padProbability h p z := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z hz hnot
    exact pad_nonrange h p z (by simpa [S] using hnot)
  rw [he]
  unfold S
  rw [Finset.sum_image (fun a _ b _ hh => embedWord_inj h hh)]
  simp_rw [padProbability_embed]

lemma pad_marginal {n k l:ℕ}(h:k ≤ l)(p:Word n k → ℝ)(z:Word n l)(i:Fin n):
    (∑ a:Fin l,padProbability h p (Function.update z i a))=
      if hz:∀ j,j≠i → (z j).val < k then
        ∑ a:Fin k,p (Function.update (fun j => if hh:j=i then a else
          ⟨(z j).val,hz j hh⟩) i a) else 0 := by
  classical
  by_cases hz:∀ j,j≠i → (z j).val < k
  · rw [dite_eq_left hz]
    let f:Fin k → Fin l := Fin.castLE h
    let S:Finset (Fin l) := Finset.univ.image f
    have he:(∑ a:Fin l,padProbability h p (Function.update z i a))=
        ∑ a∈S,padProbability h p (Function.update z i a) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a ha hn
      unfold padProbability
      apply dite_eq_right
      intro hh
      apply hn
      have ha':a.val < k := by simpa using hh i
      exact Finset.mem_image.mpr ⟨⟨a.val,ha'⟩,Finset.mem_univ _,Fin.ext rfl⟩
    rw [he]
    unfold S
    rw [Finset.sum_image (g:=f) (fun a _ b _ hh => Fin.ext (congrArg (fun x:Fin l => x.val) hh))]
    apply Finset.sum_congr rfl
    intro a ha
    unfold padProbability
    have hh:∀ j,((Function.update z i (f a)) j).val < k := by
      intro j
      by_cases hj:j=i
      · subst j;simpa [f] using a.isLt
      · simpa [Function.update_of_ne hj] using hz j hj
    rw [dite_eq_left hh]
    congr 1
    funext j
    by_cases hj:j=i
    · subst j;apply Fin.ext;simp [f]
    · apply Fin.ext;simp [Function.update_of_ne hj,hj]
  · rw [dite_eq_right hz]
    apply Finset.sum_eq_zero
    intro a ha
    unfold padProbability
    apply dite_eq_right
    intro hh
    apply hz
    intro j hj
    simpa [Function.update_of_ne hj] using hh j

/-- Literal zero padding preserves full subset NS. -/
def padBehavior {n k l:ℕ}(h:k ≤ l)(hk:0 < k)(P:Behavior n k):Behavior n l where
  prob x := padProbability h (P.prob x)
  nonneg x z := by unfold padProbability;split_ifs;exact P.nonneg _ _;norm_num
  norm x := (pad_sum h (P.prob x)).trans (P.norm x)
  ns i x z := by
    rw [pad_marginal,pad_marginal]
    by_cases hz:∀ j,j≠i → (z j).val < k
    · rw [dite_eq_left hz,dite_eq_left hz]
      let a0:Fin k := ⟨0,hk⟩
      let w:Word n k := fun j => if hj:j=i then a0 else ⟨(z j).val,hz j hj⟩
      have he(a:Fin k):Function.update (fun j => if hj:j=i then a else
          ⟨(z j).val,hz j hj⟩) i a=Function.update w i a := by
        funext j
        by_cases hj:j=i
        · subst j;simp
        · simp [Function.update_of_ne hj,hj,w]
      simp_rw [he]
      exact P.ns i x w
    · rw [dite_eq_right hz,dite_eq_right hz]

lemma pad_diag {n k l:ℕ}(hn:0 < n)(h:k ≤ l)(P:Behavior n k)(x:Input n):
    diag (padProbability h (P.prob x))=diag (P.prob x) := by
  classical
  unfold diag
  let f:Fin k → Fin l := Fin.castLE h
  let S:Finset (Fin l) := Finset.univ.image f
  have he:(∑ a:Fin l,padProbability h (P.prob x) (constant a))=
      ∑ a∈S,padProbability h (P.prob x) (constant a) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a ha hn'
    unfold padProbability
    apply dite_eq_right
    intro hh
    apply hn'
    have ha':a.val < k := hh ⟨0,hn⟩
    exact Finset.mem_image.mpr ⟨⟨a.val,ha'⟩,Finset.mem_univ _,Fin.ext rfl⟩
  change (∑ a:Fin l,padProbability h (P.prob x) (constant a))=∑ a:Fin k,P.prob x (constant a)
  rw [he]
  unfold S
  rw [Finset.sum_image (g:=f) (fun a _ b _ hh => Fin.ext (congrArg (fun x:Fin l => x.val) hh))]
  simp_rw [show ∀ a:Fin k,constant (n := n) (f a)=embedWord h (constant a) from fun a => rfl,
    padProbability_embed]

lemma pad_score {n k l:ℕ}(hn:0 < n)(hk:0 < k)(h:k ≤ l)(P:Behavior n k):
    score (padBehavior h hk P)=score P := by
  unfold score
  apply Finset.sum_congr rfl
  intro x hx
  change (if even x then (1:ℝ) else -1)*diag (padProbability h (P.prob x))=_
  rw [pad_diag hn h P x]

theorem odd_ns_exact {m k:ℕ}(hm:0 < m)(hk:3 ≤ k):
    (∃ P:Behavior (2*m+1) k,score P=ceiling m)∧
      ∀ P:Behavior (2*m+1) k,score P ≤ ceiling m := by
  refine ⟨?_,fun P => odd_ns_upper (by omega) P⟩
  obtain ⟨P,hP⟩ := ternary_attains hm
  exact ⟨padBehavior hk (by decide) P,by rw [pad_score (by omega),hP]⟩

theorem odd_binary_zero {m:ℕ}(P:Behavior (2*m+1) 2):score P=0 := by
  let W := delta P
  have he:patternSum W (0:Fin 2) ∅=W (constant 1) := by
    unfold patternSum
    have h(z:OddWord m 2):mask z 0=∅↔z=constant 1 := by
      constructor
      · intro he
        funext i
        have hn:z i≠0 := by
          intro hh
          have hm: i∈mask z 0 := (mask_mem z 0 i).mpr hh
          rw [he] at hm
          simp at hm
        have he0:(z i).val≠0 := fun h => hn (Fin.ext h)
        have hlt:(z i).val < 2 := (z i).isLt
        exact Fin.ext (by change (z i).val=1;omega)
      · rintro rfl
        ext i;simp [mask,constant]
    simp_rw [h]
    rw [Finset.sum_eq_single (constant 1)]
    · simp
    · intro z hz hne;simp [hne]
    · simp
  have hp := pattern_exact (n := 2*m+1) (by decide : 0 < 2) W (delta_vanish P) (0:Fin 2) ∅
  have hs:(-1:ℝ)^(2*m+1)= -1 := by rw [pow_succ,pow_mul];norm_num
  rw [he,Finset.card_empty,Nat.sub_zero,hs] at hp
  rw [score_delta]
  change (half (2*m+1):ℝ)*diag W=0
  unfold diag
  rw [Fin.sum_univ_two]
  change (half (2*m+1):ℝ)*(W (constant 0)+W (constant 1))=0
  change W (constant 1)=-1*W (constant 0) at hp
  rw [hp]
  ring

#print axioms odd_ns_exact
#print axioms odd_binary_zero
end UnanimousNS
