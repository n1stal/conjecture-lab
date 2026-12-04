module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open scoped BigOperators
namespace ExpectedPR
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- k independent binary PR output coordinates. -/
abbrev Bits (k:ℕ) := Fin k → ZMod 2

lemma bit_self : ∀ x:ZMod 2,x+x=0 := by decide

lemma bits_self {k:ℕ}(u:Bits k) : u+u=0 := by
  funext j
  exact bit_self (u j)

theorem bits_card (k:ℕ) : Fintype.card (Bits k)=2^k := by
  simp [Bits,Fintype.card_fun,ZMod.card]

/-- One uniform permutation box may have arbitrary input alphabets and
arbitrary permutations, with no commuting or group-structure assumption. -/
structure Data (X Y A:Type)(k:ℕ) where
  encode : A→Bits k
  decode : Bits k→A
  left_inv : ∀ a,decode (encode a)=a
  perm : X→Y→(A≃A)

abbrev Transcript (X Y:Type)(k:ℕ) := (X→Bits k) × (Y→Bits k)

def aggregate {I:Type} [Fintype I] {k:ℕ}(u:I→Bits k) : Bits k := ∑ i,u i

/-- Toggle only an active input-indexed block by the prescribed k-bit
word. All inactive blocks pass unchanged. -/
def toggle {I:Type} [DecidableEq I] {k:ℕ}(i:I)(z:Bits k)(u:I→Bits k) :
    I→Bits k :=
  fun j=>if j=i then u j+z else u j

lemma toggle_twice {I:Type} [DecidableEq I] {k:ℕ}(i:I)(z:Bits k)(u:I→Bits k) :
    toggle i z (toggle i z u)=u := by
  funext j
  by_cases h:j=i
  · simp [toggle,h,add_assoc,bits_self]
  · simp [toggle,h]

lemma aggregate_toggle {I:Type} [Fintype I] [DecidableEq I] {k:ℕ}
    (i:I)(z:Bits k)(u:I→Bits k) :
    aggregate (toggle i z u)=aggregate u+z := by
  unfold aggregate
  calc
    _ = ∑ j:I,(u j+(if j=i then z else 0)) := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h:j=i <;> simp [toggle,h]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

section Circuit
variable {X Y A:Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {k:ℕ} (P:Data X Y A k)

/-- Alice locally decodes the parity of ALL her early U blocks. -/
def aliceOut (α:Transcript X Y k) : A := P.decode (aggregate α.1)

/-- Bob locally decodes the parity of ALL his early V blocks. -/
def bobOut (β:Transcript X Y k) : A := P.decode (aggregate β.2)

/-- Actual Alice-first reconstruction: U inputs are Alice's setting
indicators; V inputs are the encoded permutation of her decoded label.
Bob queries V first, uses its parity and reverse permutation for U. -/
def forward (x:X)(y:Y)(α:Transcript X Y k) : Transcript X Y k :=
  let a := aliceOut P α
  let v := toggle y (P.encode (P.perm x y a)) α.2
  let b := P.decode (aggregate v)
  (toggle x (P.encode ((P.perm x y).symm b)) α.1,v)

/-- Reverse Bob-first reconstruction for the same physical PR equations. -/
def backward (x:X)(y:Y)(β:Transcript X Y k) : Transcript X Y k :=
  let b := bobOut P β
  let u := toggle x (P.encode ((P.perm x y).symm b)) β.1
  let a := P.decode (aggregate u)
  (u,toggle y (P.encode (P.perm x y a)) β.2)

theorem backward_forward (x:X)(y:Y)(α:Transcript X Y k) :
    backward P x y (forward P x y α)=α := by
  rcases α with ⟨u,v⟩
  simp [backward,forward,aliceOut,bobOut,toggle_twice]

theorem forward_backward (x:X)(y:Y)(β:Transcript X Y k) :
    forward P x y (backward P x y β)=β := by
  rcases β with ⟨u,v⟩
  simp [backward,forward,aliceOut,bobOut,toggle_twice]

def rawEquiv (x:X)(y:Y) : Transcript X Y k ≃ Transcript X Y k where
  toFun := forward P x y
  invFun := backward P x y
  left_inv := backward_forward P x y
  right_inv := forward_backward P x y

/-- The literal PR equations for all labelled independent binary
resources. The variables input at each local end only depend on its
external setting and its first block's local outputs. -/
structure RawConsistent (x:X)(y:Y)(α β:Transcript X Y k) : Prop where
  Ueq : ∀ x' : X,∀ j:Fin k,
    β.1 x' j = α.1 x' j +
      (if x'=x then 1 else 0)*P.encode ((P.perm x' y).symm (bobOut P β)) j
  Veq : ∀ y' : Y,∀ j:Fin k,
    β.2 y' j = α.2 y' j +
      P.encode (P.perm x y' (aliceOut P α)) j*(if y'=y then 1 else 0)

theorem forward_consistent (x:X)(y:Y)(α:Transcript X Y k) :
    RawConsistent P x y α (forward P x y α) := by
  constructor
  · intro x' j
    by_cases h:x'=x
    · subst x'; simp [forward,toggle,bobOut,Pi.add_apply]
    · simp [forward,toggle,bobOut,h]
  · intro y' j
    by_cases h:y'=y
    · subst y'; simp [forward,toggle,Pi.add_apply]
    · simp [forward,toggle,h]

theorem consistent_eq_forward (x:X)(y:Y)(α β:Transcript X Y k)
    (h:RawConsistent P x y α β) :
    β=forward P x y α := by
  have hv : β.2=toggle y (P.encode (P.perm x y (aliceOut P α))) α.2 := by
    funext y' j
    have hh := h.Veq y' j
    by_cases he:y'=y
    · subst y'; simpa [toggle,Pi.add_apply] using hh
    · simpa [toggle,he] using hh
  have hu : β.1=toggle x (P.encode ((P.perm x y).symm (bobOut P β))) α.1 := by
    funext x' j
    have hh := h.Ueq x' j
    by_cases he:x'=x
    · subst x'; simpa [toggle,Pi.add_apply] using hh
    · simpa [toggle,he] using hh
  apply Prod.ext
  · unfold forward
    rw [hu]
    simp only [bobOut,hv]
  · exact hv

theorem consistent_iff (x:X)(y:Y)(α β:Transcript X Y k) :
    RawConsistent P x y α β ↔ β=forward P x y α := by
  constructor
  · exact consistent_eq_forward P x y α β
  · intro h; subst β; exact forward_consistent P x y α

/-- Each labelled binary PR pair has mass 1/2 exactly when its parity
equation is satisfied, zero otherwise. This is the exact raw product
joint probability, for actual crossed local query orders. -/
def prBit (x y a b:ZMod 2) : ℝ :=
  if b=a+x*y then 1/2 else 0

def rawProb (x:X)(y:Y)(α β:Transcript X Y k) : ℝ :=
  (∏ x':X,∏ j:Fin k,
    prBit (if x'=x then 1 else 0)
      (P.encode ((P.perm x' y).symm (bobOut P β)) j)
      (α.1 x' j) (β.1 x' j))*
  (∏ y':Y,∏ j:Fin k,
    prBit (P.encode (P.perm x y' (aliceOut P α)) j)
      (if y'=y then 1 else 0) (α.2 y' j) (β.2 y' j))

theorem rawProb_consistent (x:X)(y:Y)(α β:Transcript X Y k)
    (h:RawConsistent P x y α β) :
    rawProb P x y α β=(1/2:ℝ)^(k*(Fintype.card X+Fintype.card Y)) := by
  have h1 (x':X)(j:Fin k) :
      prBit (if x'=x then 1 else 0)
        (P.encode ((P.perm x' y).symm (bobOut P β)) j)
        (α.1 x' j) (β.1 x' j)=(1/2:ℝ) := by
    unfold prBit
    exact ite_eq_left (h.Ueq x' j)
  have h2 (y':Y)(j:Fin k) :
      prBit (P.encode (P.perm x y' (aliceOut P α)) j)
        (if y'=y then 1 else 0) (α.2 y' j) (β.2 y' j)=(1/2:ℝ) := by
    unfold prBit
    exact ite_eq_left (h.Veq y' j)
  unfold rawProb
  simp_rw [h1,h2,Finset.prod_const,Finset.card_univ,Fintype.card_fin,←pow_mul]
  rw [←pow_add,←Nat.mul_add]

theorem rawProb_inconsistent (x:X)(y:Y)(α β:Transcript X Y k)
    (h:¬RawConsistent P x y α β) :
    rawProb P x y α β=0 := by
  classical
  by_cases hu:∀ x':X,∀ j:Fin k,
      β.1 x' j=α.1 x' j+(if x'=x then 1 else 0)*
        P.encode ((P.perm x' y).symm (bobOut P β)) j
  · have hv : ¬ ∀ y':Y,∀ j:Fin k,
        β.2 y' j=α.2 y' j+P.encode (P.perm x y' (aliceOut P α)) j*
          (if y'=y then 1 else 0) := fun hv=>h ⟨hu,hv⟩
    push Not at hv
    obtain ⟨y',j,hj⟩ := hv
    unfold rawProb
    have hrow : (∏ j':Fin k,prBit (P.encode (P.perm x y' (aliceOut P α)) j')
        (if y'=y then 1 else 0) (α.2 y' j') (β.2 y' j'))=0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      exact ite_eq_right hj
    have hall : (∏ y'':Y,∏ j':Fin k,
        prBit (P.encode (P.perm x y'' (aliceOut P α)) j')
        (if y''=y then 1 else 0) (α.2 y'' j') (β.2 y'' j'))=0 :=
      Finset.prod_eq_zero (Finset.mem_univ y') hrow
    rw [hall,mul_zero]
  · push Not at hu
    obtain ⟨x',j,hj⟩ := hu
    unfold rawProb
    have hrow : (∏ j':Fin k,prBit (if x'=x then 1 else 0)
        (P.encode ((P.perm x' y).symm (bobOut P β)) j')
        (α.1 x' j') (β.1 x' j'))=0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      exact ite_eq_right hj
    have hall : (∏ x'':X,∏ j':Fin k,
        prBit (if x''=x then 1 else 0)
          (P.encode ((P.perm x'' y).symm (bobOut P β)) j')
          (α.1 x'' j') (β.1 x'' j'))=0 :=
      Finset.prod_eq_zero (Finset.mem_univ x') hrow
    rw [hall,zero_mul]

theorem rawProb_formula (x:X)(y:Y)(α β:Transcript X Y k) :
    rawProb P x y α β =
      if β=forward P x y α then
        (1/2:ℝ)^(k*(Fintype.card X+Fintype.card Y)) else 0 := by
  classical
  by_cases h:β=forward P x y α
  · rw [ite_eq_left h]
    exact rawProb_consistent P x y α β ((consistent_iff P x y α β).mpr h)
  · rw [ite_eq_right h]
    exact rawProb_inconsistent P x y α β (fun hc=>h ((consistent_iff P x y α β).mp hc))

lemma forward_V_aggregate (x:X)(y:Y)(α:Transcript X Y k) :
    aggregate (forward P x y α).2 =
      aggregate α.2+P.encode (P.perm x y (aliceOut P α)) := by
  unfold forward
  exact aggregate_toggle _ _ _

lemma forward_U_aggregate (x:X)(y:Y)(α:Transcript X Y k) :
    aggregate (forward P x y α).1 =
      aggregate α.1+P.encode ((P.perm x y).symm (bobOut P (forward P x y α))) := by
  unfold forward bobOut
  exact aggregate_toggle _ _ _

def valid (u:Bits k) : Prop := P.encode (P.decode u)=u

/-- Alice can identify success from her own two local aggregate words. -/
def aliceSuccess (α:Transcript X Y k) : Prop :=
  valid P (aggregate α.1) ∧ aggregate α.2=0

/-- Bob uses the analogous criterion, but with his V block decoded. -/
def bobSuccess (β:Transcript X Y k) : Prop :=
  valid P (aggregate β.2) ∧ aggregate β.1=0

theorem success_output (x:X)(y:Y)(α:Transcript X Y k)
    (ha:aliceSuccess P α) :
    bobOut P (forward P x y α)=P.perm x y (aliceOut P α) := by
  unfold bobOut
  rw [forward_V_aggregate,ha.2,zero_add,P.left_inv]

/-- The two stopping flags agree on EVERY consistent raw transcript,
not merely with high probability; the successful labels obey the
exact target permutation. -/
theorem success_agreement (x:X)(y:Y)(α:Transcript X Y k) :
    aliceSuccess P α ↔ bobSuccess P (forward P x y α) := by
  constructor
  · intro ha
    have hb := success_output P x y α ha
    constructor
    · unfold valid
      rw [forward_V_aggregate,ha.2,zero_add,P.left_inv]
    · rw [forward_U_aggregate,hb,(P.perm x y).symm_apply_apply]
      have hv : P.encode (aliceOut P α)=aggregate α.1 := ha.1
      rw [hv,bits_self]
  · intro hb
    have hz := hb.2
    rw [forward_U_aggregate] at hz
    let b := bobOut P (forward P x y α)
    have hu : aggregate α.1=P.encode ((P.perm x y).symm b) := by
      calc
        aggregate α.1 =
            (aggregate α.1+P.encode ((P.perm x y).symm b))+
            P.encode ((P.perm x y).symm b) := by rw [add_assoc,bits_self,add_zero]
        _ = _ := by rw [hz,zero_add]
    have ha : aliceOut P α=(P.perm x y).symm b := by
      unfold aliceOut
      rw [hu,P.left_inv]
    constructor
    · unfold valid
      rw [hu,P.left_inv]
    · have hw : P.encode b=aggregate (forward P x y α).2 := hb.1
      rw [forward_V_aggregate,ha,(P.perm x y).apply_symm_apply] at hw
      have h := add_left_cancel (show P.encode b+0=
          P.encode b+aggregate α.2 by simpa [add_comm] using hw)
      exact h.symm

theorem good_label_iff (x:X)(y:Y)(α:Transcript X Y k)(a:A) :
    aliceSuccess P α ∧ aliceOut P α=a ↔
      aggregate α.1=P.encode a ∧ aggregate α.2=0 := by
  constructor
  · rintro ⟨hs,he⟩
    have hv : P.encode (aliceOut P α)=aggregate α.1 := hs.1
    rw [he] at hv
    exact ⟨hv.symm,hs.2⟩
  · rintro ⟨h1,h2⟩
    constructor
    · exact ⟨by unfold valid; rw [h1,P.left_inv],h2⟩
    · unfold aliceOut; rw [h1,P.left_inv]

end Circuit

#print axioms rawProb_formula
#print axioms rawEquiv
#print axioms success_agreement
#print axioms success_output
end ExpectedPR

