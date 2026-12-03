module
public import SupportPacking
public import FacetBridge
public import TieContrast
@[expose] public section
namespace GillBell.Packing
open scoped BigOperators
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B]
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def actualFn (f : (X→Bool)→(Y→Bool)→ℝ) : Prop :=
  ∃ H:X→Y→Bool→Bool→ℝ, ∀ a b, payoff H a b=f a b

theorem actual_cell (x:X) (y:Y) (K:Bool→Bool→ℝ) :
    actualFn (fun a b=>K (a x) (b y)) := by
  refine ⟨fun i j p q=>if i=x then (if j=y then K p q else 0) else 0,?_⟩
  intro a b
  classical
  simp [payoff,Finset.sum_ite_eq']

omit [DecidableEq X] [DecidableEq Y] in
theorem actual_sum {T : Type} [Fintype T] (f:T→(X→Bool)→(Y→Bool)→ℝ)
    (h:∀t,actualFn (f t)) : actualFn (fun a b=>∑ t,f t a b) := by
  classical
  choose M hM using h
  refine ⟨fun i j p q=>∑t,M t i j p q,?_⟩
  intro a b
  simp_rw [←hM]
  unfold payoff
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

omit [DecidableEq X] [DecidableEq Y] in
theorem actual_add (f g:(X→Bool)→(Y→Bool)→ℝ) (hf:actualFn f) (hg:actualFn g) :
    actualFn (fun a b=>f a b+g a b) := by
  obtain ⟨H,hH⟩:=hf
  obtain ⟨K,hK⟩:=hg
  refine ⟨fun i j p q=>H i j p q+K i j p q,?_⟩
  intro a b
  change _=f a b+g a b
  rw [←hH a b,←hK a b]
  simp [payoff,Finset.sum_add_distrib]

theorem actual_basis (ax:A→X) (byy:B→Y) (y₀:Y) (τ:B→A→ℝ) (z:Coef A B) :
    actualFn (fun a b=>ev τ z (a∘ax) (b∘byy)-z.1) := by
  have hA : actualFn (fun (a:X→Bool) (_:Y→Bool)=>∑ i,z.2.1 i * bit (a (ax i))) :=
    actual_sum _ (fun i=>actual_cell (ax i) y₀ (fun p _=>z.2.1 i*bit p))
  have hC : actualFn (fun (a:X→Bool) (b:Y→Bool)=>∑ j,∑ i,
      (z.2.2 j i*bit (a (ax i))-z.2.2 j i*τ j i)*bit (b (byy j))) :=
    actual_sum _ (fun j=>actual_sum _ (fun i=>actual_cell (ax i) (byy j)
      (fun p q=>(z.2.2 j i*bit p-z.2.2 j i*τ j i)*bit q)))
  convert actual_add _ _ hA hC using 1
  funext a b
  simp [ev,←Finset.sum_sub_distrib,Finset.sum_mul]
  ring

theorem facet_condition (W:X→Y→Bool→Bool→ℝ) (L:ℝ) (hf:ProperFacet W L)
    (ax:A→X) (byy:B→Y) (rx:X→A) (ry:Y→B)
    (ha:Function.LeftInverse rx ax) (hb:Function.LeftInverse ry byy)
    (y₀:Y) (τ:B→A→ℝ) (z:Coef A B)
    (hz:∀a b,payoff W a b=L→ev τ z (a∘ax) (b∘byy)=0) :
    ∃ k:ℝ,∀ w:(A→Bool)×(B→Bool),
      ev τ z w.1 w.2=k*(L-payoff W (w.1∘rx) (w.2∘ry)) := by
  obtain ⟨H,hH⟩:=actual_basis ax byy y₀ τ z
  have hneg (a:X→Bool) (b:Y→Bool) :
      z.1-payoff (fun i j p q=> -H i j p q) a b=ev τ z (a∘ax) (b∘byy) := by
    have h:=hH a b
    simp [payoff,Finset.sum_neg_distrib] at h ⊢
    linarith
  obtain ⟨k,hk⟩:=hf.1 (fun i j p q=> -H i j p q) z.1
    (fun a b h=>by rw [hneg];exact hz a b h)
  refine ⟨k,?_⟩
  intro w
  have h:=hk (w.1∘rx) (w.2∘ry)
  rw [hneg] at h
  have h1 : (w.1∘rx)∘ax=w.1 := funext (fun x=>congrArg w.1 (ha x))
  have h2 : (w.2∘ry)∘byy=w.2 := funext (fun y=>congrArg w.2 (hb y))
  rwa [h1,h2] at h

/-- Individual Bob column payoff and its original deterministic table. -/
def colVal (W:X→Y→Bool→Bool→ℝ) (a:X→Bool) (j:Y) (q:Bool) : ℝ := ∑i,W i j (a i) q
def colDiff (W:X→Y→Bool→Bool→ℝ) (a:X→Bool) (j:Y) : ℝ :=
  colVal W a j true-colVal W a j false
def swapW (W:X→Y→Bool→Bool→ℝ) (j:Y) (i:X) (q p:Bool) : ℝ := W i j p q

omit [DecidableEq X] [DecidableEq Y] in
theorem swap_score (W:X→Y→Bool→Bool→ℝ) (a:X→Bool) (b:Y→Bool) :
    payoff (swapW W) b a=payoff W a b := Finset.sum_comm

omit [DecidableEq X] in
theorem score_update (W:X→Y→Bool→Bool→ℝ) (a:X→Bool) (b:Y→Bool) (j:Y) (v:Bool) :
    payoff W a (Function.update b j v)-payoff W a b=colVal W a j v-colVal W a j (b j) := by
  classical
  have h (b':Y→Bool) : payoff W a b'=∑ k,colVal W a k (b' k) := Finset.sum_comm
  rw [h,h,←Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Function.update_of_ne hk]
  · simp

theorem restrict_tie (W:X→Y→Bool→Bool→ℝ) (L:ℝ)
    (hno:∀ a₂ a₃ b₂ b₃ ε u v,0<ε → restrictedBornScore (swapW W) a₂ a₃ b₂ b₃ ε u v≤L)
    (a a':X→Bool) (b b':Y→Bool) (h:payoff W a b=L) (h':payoff W a' b'=L) (j:Y)
    (h1:colDiff W a j=0) (h2:colDiff W a' j=0) (i:X)
    (hn:W i j false false-W i j false true-W i j true false+W i j true true ≠ 0) :
    a i=a' i := by
  have e : colVal W a j true=colVal W a j false := sub_eq_zero.mp h1
  have e' : colVal W a' j true=colVal W a' j false := sub_eq_zero.mp h2
  have ef : ∀ q,colVal W a j false=colVal W a j q := by intro q;cases q<;>simp [e]
  have et : ∀ q,colVal W a' j true=colVal W a' j q := by intro q;cases q<;>simp [e']
  let b₀:=Function.update b j false
  let b₁:=Function.update b' j true
  have h0 : payoff (swapW W) b₀ a=L := by
    rw [swap_score]
    have ht:=score_update W a b j false
    rw [ef (b j),sub_self,h] at ht
    exact sub_eq_zero.mp ht
  have h3 : payoff (swapW W) b₁ a'=L := by
    rw [swap_score]
    have ht:=score_update W a' b' j true
    rw [et (b' j),sub_self,h'] at ht
    exact sub_eq_zero.mp ht
  have ht0 : (∑i,swapW W j i (b₀ j) (a i))=(∑i,swapW W j i (b₁ j) (a i)) := by
    simpa [swapW,colVal,b₀,b₁] using e.symm
  have ht1 : (∑i,swapW W j i (b₀ j) (a' i))=(∑i,swapW W j i (b₁ j) (a' i)) := by
    simpa [swapW,colVal,b₀,b₁] using e'.symm
  have ht:=no_advantage_tied_contrast (swapW W) L b₀ b₁ a a' h0 h3 hno j ht0 ht1 i
  simp [swapW,b₀,b₁] at ht
  cases e1:a i <;> cases e2:a' i <;> simp_all <;> exfalso <;> apply hn <;> linarith

def cross (W:X→Y→Bool→Bool→ℝ) (i:X) (j:Y) : ℝ :=
  W i j false false-W i j false true-W i j true false+W i j true true

omit [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem field_eq (W:X→Y→Bool→Bool→ℝ) (j:Y) (a a':X→Bool)
    (hs:∀i,cross W i j≠0→a i=a' i) : colDiff W a j=colDiff W a' j := by
  simp only [colDiff,colVal,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hc:cross W i j=0
  · unfold cross at hc
    cases a i <;> cases a' i <;> linarith
  · rw [hs i hc]

omit [DecidableEq X] in
theorem choose_or_tie (W:X→Y→Bool→Bool→ℝ) (L:ℝ) (hm:∀a b,payoff W a b≤L)
    (a:X→Bool) (b:Y→Bool) (h:payoff W a b=L) (j:Y) :
    b j=decide (0<colDiff W a j) ∨ colDiff W a j=0 := by
  have e (v:Bool) : colVal W a j v≤colVal W a j (b j) := by
    have h0:=hm a (Function.update b j v)
    have ht:=score_update W a b j v
    rw [h] at ht
    linarith
  cases eb:b j
  · have ee:=e true
    rw [eb] at ee
    left
    simp [colDiff,not_lt.mpr (sub_nonpos.mpr ee)]
  · have ee:=e false
    rw [eb] at ee
    have eh : 0≤colDiff W a j := sub_nonneg.mpr ee
    by_cases hp:0<colDiff W a j
    · exact Or.inl (by simp [hp])
    · exact Or.inr (le_antisymm (not_lt.mp hp) eh)

/-- Genuine Gill consequence: a shared support of full nonzero cross-coefficients cannot carry too
many Bob columns on a proper classical binary facet without a finite-dimensional quantum violation.
This uses *only* the explicit previously-constructed entangled two-qubit rotation family. -/
theorem physical_support_packing (W:X→Y→Bool→Bool→ℝ) (L:ℝ) (hf:ProperFacet W L)
    (hm:∀a b,payoff W a b≤L)
    (hno:∀ a₂ a₃ b₂ b₃ ε u v,0<ε → restrictedBornScore (swapW W) a₂ a₃ b₂ b₃ ε u v≤L)
    (ax:A→X) (byy:B→Y) (rx:X→A) (ry:Y→B)
    (ha:Function.LeftInverse rx ax) (hb:Function.LeftInverse ry byy)
    (y₀:Y) (hs:∀i j,cross W i (byy j) ≠0 ↔ ∃ k,ax k=i) :
    Fintype.card A*(Fintype.card B+1)≤2^Fintype.card A := by
  classical
  have hreps (j:B) : ∃ t:A→Bool,∀a b,payoff W a b=L→colDiff W a (byy j)=0→
      ∀i,a (ax i)=t i := by
    by_cases h:∃a b,payoff W a b=L ∧ colDiff W a (byy j)=0
    · obtain ⟨a',b',h',e'⟩:=h
      exact ⟨a'∘ax,fun a b h e i=>restrict_tie W L hno a a' b b' h h' (byy j) e e' (ax i)
        ((hs (ax i) j).2 ⟨i,rfl⟩)⟩
    · exact ⟨fun _=>false,fun a b h' e _=>False.elim (h ⟨a,b,h',e⟩)⟩
  choose t ht using hreps
  let τ := fun j i=>bit (t j i)
  let R:Type:={p:(X→Bool)×(Y→Bool) // payoff W p.1 p.2=L}
  let ap : R→A→Bool := fun r=>r.1.1∘ax
  let bp : R→B→Bool := fun r=>r.1.2∘byy
  let response := fun (a:A→Bool) (j:B)=>decide (0<colDiff W (a∘rx) (byy j))
  let F := fun (w:(A→Bool)×(B→Bool))=>L-payoff W (w.1∘rx) (w.2∘ry)
  apply support_packing τ ap bp response (F:=F)
  · intro r j
    have hfield:colDiff W r.1.1 (byy j)=colDiff W ((ap r)∘rx) (byy j) := by
      apply field_eq
      intro i h
      obtain ⟨k,rfl⟩:=(hs i j).1 h
      exact (congrArg (fun k=>r.1.1 (ax k)) (ha k)).symm
    obtain h|h:=choose_or_tie W L hm r.1.1 r.1.2 r.2 (byy j)
    · left
      change _=decide _
      rw [←hfield]
      exact h
    · right
      intro i
      exact congrArg bit (ht j r.1.1 r.1.2 r.2 h i)
  · intro z hz
    exact facet_condition W L hf ax byy rx ry ha hb y₀ τ z
      (fun a b h=>hz ⟨(a,b),h⟩)

theorem physical_surplus_violation (W:X→Y→Bool→Bool→ℝ) (L:ℝ) (hf:ProperFacet W L)
    (hm:∀a b,payoff W a b≤L)
    (ax:A→X) (byy:B→Y) (rx:X→A) (ry:Y→B)
    (ha:Function.LeftInverse rx ax) (hb:Function.LeftInverse ry byy)
    (y₀:Y) (hs:∀i j,cross W i (byy j) ≠0 ↔ ∃ k,ax k=i)
    (hcount:2^Fintype.card A<Fintype.card A*(Fintype.card B+1)) :
    ∃ a₂ a₃ b₂ b₃ ε u v,0<ε ∧ L<restrictedBornScore (swapW W) a₂ a₃ b₂ b₃ ε u v := by
  by_contra! hno
  exact (not_le.mpr hcount) (physical_support_packing W L hf hm hno ax byy rx ry ha hb y₀ hs)

#print axioms physical_support_packing
#print axioms physical_surplus_violation
end
end GillBell.Packing

