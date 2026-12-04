module

public import CausalProof.BoxCarry
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Positivity

@[expose] public section


/-! Actual probability distributions of finite local wirings, including
independent finite shared coins. The support inequality gives a lower
bound on total variation; a shared additive uniform coin attains it. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace SameOrderBox
open scoped BigOperators
open Finset

section Generic
variable {Ω β : Type*} [Fintype Ω] [DecidableEq Ω]
  [Fintype β] [DecidableEq β]

noncomputable def uniformPush (f : Ω → β) (z : β) : ℚ :=
  (((Finset.univ : Finset Ω).filter (fun a => f a=z)).card : ℚ) /
    (Fintype.card Ω : ℚ)

theorem uniformPush_nonnegative (f : Ω → β) (z : β) :
    0 ≤ uniformPush f z := by unfold uniformPush; positivity

theorem uniformPush_event (f : Ω → β) (S : Finset β) :
    (∑ z∈S,uniformPush f z) =
      (((Finset.univ : Finset Ω).filter (fun a=>f a∈S)).card:ℚ) /
      (Fintype.card Ω:ℚ) := by
  classical
  unfold uniformPush
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
  exact congrArg (fun k : ℕ => (k:ℚ)*(Fintype.card Ω:ℚ)⁻¹)
    (Finset.sum_card_fiberwise_eq_card_filter Finset.univ S f)

theorem uniformPush_normalized [Nonempty Ω] (f : Ω → β) :
    (∑ z,uniformPush f z)=1 := by
  rw [uniformPush_event]
  have h : (Fintype.card Ω:ℚ)≠0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card Ω≠0)
  simp [h]

def TV (p q : β→ℚ) : ℚ := (∑ z,|p z-q z|)/2

/-- The exact variation deficit on a prescribed legal support. -/
theorem TV_ge_outside (p q : β→ℚ) (S : Finset β)
    (hp : ∀ z,0≤p z) (hq : ∀ z∉S,q z=0)
    (hsP : (∑ z,p z)=1) (hsQ : (∑ z,q z)=1) :
    (∑ z∈Finset.univ\S,p z)≤TV p q := by
  classical
  let C := Finset.univ\S
  have hp' : (∑ z∈C,p z)+(∑ z∈S,p z)=1 := by
    rw [Finset.sum_sdiff (Finset.subset_univ S),hsP]
  have hq0 : (∑ z∈C,q z)=0 := by
    apply Finset.sum_eq_zero
    intro z hz
    exact hq z (Finset.mem_sdiff.mp hz).2
  have hq' : (∑ z∈S,q z)=1 := by
    have h:=Finset.sum_sdiff (Finset.subset_univ S) (f:=q)
    change (∑ z∈C,q z)+(∑ z∈S,q z)=∑ z,q z at h
    rw [hq0,zero_add,hsQ] at h
    exact h
  have ha : (∑ z∈C,|p z-q z|)=∑ z∈C,p z := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [hq z (Finset.mem_sdiff.mp hz).2,sub_zero,abs_of_nonneg (hp z)]
  have hb : (∑ z∈C,p z)≤∑ z∈S,|p z-q z| := by
    calc
      _ = (∑ z∈S,q z)-(∑ z∈S,p z) := by linarith only [hp',hq']
      _ = ∑ z∈S,(q z-p z) := by rw [Finset.sum_sub_distrib]
      _ ≤ _ := Finset.sum_le_sum (fun z _=>by rw [abs_sub_comm];exact le_abs_self _)
  have ht := Finset.sum_sdiff (Finset.subset_univ S) (f:=fun z=>|p z-q z|)
  change (∑ z∈C,|p z-q z|)+(∑ z∈S,|p z-q z|)=∑ z,|p z-q z| at ht
  rw [ha] at ht
  unfold TV
  change (∑ z∈C,p z)≤_
  linarith only [hb,ht]

theorem TV_eq_outside (p q : β→ℚ) (S : Finset β)
    (hp : ∀ z,0≤p z) (hq : ∀ z∉S,q z=0)
    (hsP : (∑ z,p z)=1) (hsQ : (∑ z,q z)=1)
    (hle : ∀ z∈S,p z≤q z) :
    TV p q = ∑ z∈Finset.univ\S,p z := by
  classical
  apply le_antisymm _ (TV_ge_outside p q S hp hq hsP hsQ)
  let C := Finset.univ\S
  have hp' : (∑ z∈C,p z)+(∑ z∈S,p z)=1 := by
    rw [Finset.sum_sdiff (Finset.subset_univ S),hsP]
  have hq0 : (∑ z∈C,q z)=0 := by
    exact Finset.sum_eq_zero fun z hz=>hq z (Finset.mem_sdiff.mp hz).2
  have hq' : (∑ z∈S,q z)=1 := by
    have h:=Finset.sum_sdiff (Finset.subset_univ S) (f:=q)
    change (∑ z∈C,q z)+(∑ z∈S,q z)=∑ z,q z at h
    rw [hq0,zero_add,hsQ] at h
    exact h
  have ha : (∑ z∈C,|p z-q z|)=∑ z∈C,p z := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [hq z (Finset.mem_sdiff.mp hz).2,sub_zero,abs_of_nonneg (hp z)]
  have hb : (∑ z∈S,|p z-q z|)=(∑ z∈S,q z)-(∑ z∈S,p z) := by
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    rw [abs_of_nonpos (sub_nonpos.mpr (hle z hz))]
    abel
  have ht := Finset.sum_sdiff (Finset.subset_univ S) (f:=fun z=>|p z-q z|)
  change (∑ z∈C,|p z-q z|)+(∑ z∈S,|p z-q z|)=∑ z,|p z-q z| at ht
  rw [ha,hb] at ht
  unfold TV
  change _≤∑ z∈C,p z
  linarith only [hp',hq',ht]
end Generic

variable {d : ℕ→ℕ} [∀ j,NeZero (d j)]
  {e n : ℕ} [NeZero e]

def outputPair (P : FiniteProtocol d e n) (x y : Bool) (a : History d n) :
    ZMod e × ZMod e :=
  (P.outputA x a,P.outputB y ((finiteMap P x y).apply n a))

noncomputable def outputLaw (P : FiniteProtocol d e n) (x y : Bool) :
    ZMod e × ZMod e → ℚ := uniformPush (outputPair P x y)

def targetPair (e : ℕ) (x y : Bool) (z : ZMod e) : ZMod e × ZMod e :=
  (z,z+bitProduct x y e)

noncomputable def targetLaw (e : ℕ) [NeZero e] (x y : Bool) :
    ZMod e × ZMod e → ℚ := uniformPush (targetPair e x y)

noncomputable def legalSet (e : ℕ) [NeZero e] (x y : Bool) :
    Finset (ZMod e × ZMod e) := by
  classical
  exact Finset.univ.filter (fun z=>z.2=z.1+bitProduct x y e)

theorem targetLaw_formula (x y : Bool) (z : ZMod e × ZMod e) :
    targetLaw e x y z = if z.2=z.1+bitProduct x y e then 1/(e:ℚ) else 0 := by
  classical
  unfold targetLaw uniformPush
  rw [ZMod.card]
  by_cases h : z.2=z.1+bitProduct x y e
  · have he : ((Finset.univ : Finset (ZMod e)).filter
        (fun a=>targetPair e x y a=z))={z.1} := by
      ext a
      constructor
      · intro ha
        have hv := (Finset.mem_filter.mp ha).2
        exact Finset.mem_singleton.mpr (congrArg Prod.fst hv)
      · intro ha
        have ha' := Finset.mem_singleton.mp ha
        subst a
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Prod.ext rfl h.symm⟩
    rw [he,card_singleton,ite_eq_left h,Nat.cast_one]
  · have he : ((Finset.univ : Finset (ZMod e)).filter
        (fun a=>targetPair e x y a=z))=∅ := by
      ext a
      constructor
      · intro ha
        have hv := (Finset.mem_filter.mp ha).2
        have h1 : a=z.1 := congrArg Prod.fst hv
        have h2 : a+bitProduct x y e=z.2 := congrArg Prod.snd hv
        exact False.elim (h (by rw [←h1,←h2]))
      · intro ha
        simp at ha
    rw [he,card_empty,ite_eq_right h,Nat.cast_zero,zero_div]

theorem history_nonempty (d : ℕ→ℕ) [∀ j,NeZero (d j)] (n : ℕ) :
    Nonempty (History d n) :=
  Fintype.card_pos_iff.mp (by rw [history_card];exact capacity_pos d n)

theorem outputLaw_outside (P : FiniteProtocol d e n) (x y : Bool) :
    (∑ z∈Finset.univ\legalSet e x y,outputLaw P x y z) =
      ((badSet P x y).card:ℚ)/(capacity d n:ℚ) := by
  classical
  unfold outputLaw
  rw [uniformPush_event,history_card]
  have hs : ((Finset.univ : Finset (History d n)).filter
      (fun a => outputPair P x y a ∈ Finset.univ\legalSet e x y))=badSet P x y := by
    ext a
    simp [legalSet,badSet,outputPair]
  rw [hs]

theorem outputLaw_TV_lower (P : FiniteProtocol d e n) (x y : Bool) :
    ((badSet P x y).card:ℚ)/(capacity d n:ℚ) ≤
      TV (outputLaw P x y) (targetLaw e x y) := by
  classical
  letI := history_nonempty d n
  rw [←outputLaw_outside]
  apply TV_ge_outside _ _ (legalSet e x y)
  · exact uniformPush_nonnegative _
  · intro z hz
    rw [targetLaw_formula]
    have hh : z.2≠z.1+bitProduct x y e := by simpa [legalSet] using hz
    rw [ite_eq_right hh]
  · exact uniformPush_normalized _
  · exact uniformPush_normalized _

/-- A single independent uniform common additive coin is permitted shared
randomness; it does not change any modular support relation. -/
def twirledPair (P : FiniteProtocol d e n) (x y : Bool)
    (a : History d n × ZMod e) : ZMod e × ZMod e :=
  let z:=outputPair P x y a.1
  (z.1+a.2,z.2+a.2)

noncomputable def twirledLaw (P : FiniteProtocol d e n) (x y : Bool) :
    ZMod e × ZMod e→ℚ := uniformPush (twirledPair P x y)

def shiftEmbedding (P : FiniteProtocol d e n) (x : Bool) (v : ZMod e) :
    History d n ↪ History d n × ZMod e where
  toFun a := (a,v-P.outputA x a)
  inj' a b h := congrArg Prod.fst h

theorem twirledLaw_legal_le (P : FiniteProtocol d e n) (x y : Bool)
    (z : ZMod e × ZMod e) (hz : z∈legalSet e x y) :
    twirledLaw P x y z≤targetLaw e x y z := by
  classical
  have hleg : z.2=z.1+bitProduct x y e := (mem_filter.mp hz).2
  rw [targetLaw_formula,ite_eq_left hleg]
  unfold twirledLaw uniformPush
  rw [Fintype.card_prod,history_card,ZMod.card,Nat.cast_mul]
  have hsub : ((Finset.univ : Finset (History d n × ZMod e)).filter
      (fun a=>twirledPair P x y a=z)) ⊆
        Finset.univ.map (shiftEmbedding P x z.1) := by
    intro a ha
    have h := (mem_filter.mp ha).2
    have hfirst : P.outputA x a.1+a.2=z.1 := congrArg Prod.fst h
    have hcoin : z.1-P.outputA x a.1=a.2 := by rw [←hfirst];abel
    exact Finset.mem_map.mpr ⟨a.1,mem_univ _,Prod.ext rfl hcoin⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_map,card_univ,history_card] at hc
  have hcR : (((Finset.univ : Finset (History d n × ZMod e)).filter
      (fun a=>twirledPair P x y a=z)).card:ℚ)≤(capacity d n:ℚ) := by exact_mod_cast hc
  have hD:(0:ℚ)<capacity d n := by exact_mod_cast capacity_pos d n
  have he:(0:ℚ)<e := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne e)
  calc
    _ ≤ (capacity d n:ℚ)/((capacity d n:ℚ)*(e:ℚ)) :=
      div_le_div_of_nonneg_right hcR (mul_nonneg hD.le he.le)
    _ = 1/(e:ℚ) := by field_simp

theorem twirledLaw_outside (P : FiniteProtocol d e n) (x y : Bool) :
    (∑ z∈Finset.univ\legalSet e x y,twirledLaw P x y z)=
      ((badSet P x y).card:ℚ)/(capacity d n:ℚ) := by
  classical
  unfold twirledLaw
  rw [uniformPush_event,Fintype.card_prod,history_card,ZMod.card,Nat.cast_mul]
  have hset : ((Finset.univ : Finset (History d n × ZMod e)).filter
      (fun a=>twirledPair P x y a∈Finset.univ\legalSet e x y)) =
      (badSet P x y).product (Finset.univ : Finset (ZMod e)) := by
    ext a
    simp only [mem_filter,mem_univ,true_and,and_true,mem_sdiff,legalSet,
      Finset.product_eq_sprod,mem_product,badSet,twirledPair,outputPair]
    have h : P.outputB y ((finiteMap P x y).apply n a.1)+a.2 =
        P.outputA x a.1+a.2+bitProduct x y e ↔
        P.outputB y ((finiteMap P x y).apply n a.1) =
          P.outputA x a.1+bitProduct x y e := by
      constructor
      · intro hh
        exact add_right_cancel (hh.trans (by abel))
      · intro hh
        rw [hh]
        abel
    exact not_congr h
  rw [hset,Finset.product_eq_sprod,Finset.card_product,card_univ,ZMod.card,Nat.cast_mul]
  have hD:(0:ℚ)<capacity d n := by exact_mod_cast capacity_pos d n
  have he:(0:ℚ)<e := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne e)
  field_simp

/-- This is actual total variation, not just support error, because the
legal outputs have become uniform under the independent shared shift. -/
theorem twirledLaw_TV_exact (P : FiniteProtocol d e n) (x y : Bool) :
    TV (twirledLaw P x y) (targetLaw e x y)=
      ((badSet P x y).card:ℚ)/(capacity d n:ℚ) := by
  classical
  letI := history_nonempty d n
  rw [←twirledLaw_outside]
  apply TV_eq_outside _ _ (legalSet e x y)
  · exact uniformPush_nonnegative _
  · intro z hz
    rw [targetLaw_formula]
    have hh : z.2≠z.1+bitProduct x y e := by simpa [legalSet] using hz
    rw [ite_eq_right hh]
  · exact uniformPush_normalized _
  · exact uniformPush_normalized _
  · exact twirledLaw_legal_le P x y

def meanFour (f : Bool→Bool→ℚ) : ℚ :=
  (f false false+f false true+f true false+f true true)/4

theorem twirled_mean_TV (P : FiniteProtocol d e n) :
    meanFour (fun x y=>TV (twirledLaw P x y) (targetLaw e x y)) =
      averageBad P := by
  simp only [meanFour,twirledLaw_TV_exact,averageBad,badTotal,Nat.cast_add]
  have hD:(0:ℚ)<capacity d n := by exact_mod_cast capacity_pos d n
  field_simp

theorem carry_exact_mean_TV (hd : ∀ j,2≤d j) :
    meanFour (fun x y=>TV (twirledLaw (carryProtocol d e n) x y) (targetLaw e x y)) =
      if e∣capacity d n then 0 else 1/(4*(capacity d n:ℚ)) := by
  rw [twirled_mean_TV,carry_average_error_exact hd]

#print axioms outputLaw_TV_lower
#print axioms twirledLaw_TV_exact
#print axioms carry_exact_mean_TV
end SameOrderBox
