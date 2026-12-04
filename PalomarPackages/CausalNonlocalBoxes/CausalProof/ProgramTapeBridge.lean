module
public import CausalProof.ProgramCursor
public import Mathlib.MeasureTheory.OuterMeasure.Operations

@[expose] public section
noncomputable section
namespace CommonMonodromy
open SameOrderBox MeasureTheory
open scoped BigOperators ENNReal
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
local instance (p:Prop):Decidable p:=Classical.propDecidable p

variable {q:ℕ}[NeZero q]{X Y A B:Type}

/-- The finite indexed program itself supplies both stable local
strategies in the earlier literal prefix-history model. -/
def compileProtocol (P:SyncProgram q A A X Y):GProtocol (constantSizes q) X Y A :=
  ⟨compileA P,compileB P⟩

theorem compiled_before (P:SyncProgram q A A X Y)(x:X)(y:Y)
    (n:ℕ)(hn:n<P.length)(w:History (constantSizes q) n):
    (compileProtocol P).alice.output x n w=none∧
    (compileProtocol P).bob.output y n ((gMap (compileProtocol P) x y).apply n w)=none := by
  let C:=advance stepJoint (JointCursor.mk P x y) n w
  have hl:0<cursorLength C:=by
    change 0<cursorLength (advance stepJoint (JointCursor.mk P x y) n w)
    rw [advance_length];omega
  have h:=cursor_pending C hl
  have hp:=compile_pair_proj P x y n w
  change outA (advance stepA (CursorA.mk P x) n w)=none∧
    outB (advance stepB (CursorB.mk P y) n
      (run (constantSizes q)
        (gWire (constantSizes q) (compileA P).input (compileB P).input x y n) w))=none
  rw [←hp.1,←hp.2]
  exact h

theorem compiled_after {G:Type}[Group G]
    (P:SyncProgram q G G X Y)(f:X → Y → G)(hP:GroupSupport P f)
    (x:X)(y:Y)(n:ℕ)(hn:P.length≤n)(w:History (constantSizes q) n):
    ∃ g h:G,(compileProtocol P).alice.output x n w=some g∧
    (compileProtocol P).bob.output y n ((gMap (compileProtocol P) x y).apply n w)=some h∧
    h=f x y*g := by
  let C:=advance stepJoint (JointCursor.mk P x y) n w
  have hl:cursorLength C=0:=by
    change cursorLength (advance stepJoint (JointCursor.mk P x y) n w)=0
    rw [advance_length];omega
  obtain ⟨g,h,hg,hh,he⟩:=cursor_done C hl
  have hp:=compile_pair_proj P x y n w
  have hs:=advance_support P f hP x y n w (fun _ => 0)
  change (cursorEval C (fun _ => 0) n).2=f x y*(cursorEval C (fun _ => 0) n).1 at hs
  rw [he] at hs
  refine ⟨g,h,?_,?_,hs⟩
  · change outA (advance stepA (CursorA.mk P x) n w)=some g
    rw [←hp.1]
    exact hg
  · change outB (advance stepB (CursorB.mk P y) n
      (run (constantSizes q)
        (gWire (constantSizes q) (compileA P).input (compileB P).input x y n) w))=some h
    rw [←hp.2]
    exact hh

/-- Local output postprocessing remains local even when the function
depends on the shared seed and on that party's original input. -/
def mapLocal {d:ℕ → ℕ}{I G C:Type}(S:GLocal d I G)(f:I → G → C):GLocal d I C where
  input:=S.input
  output x n w:=(S.output x n w).map (f x)
  stable:=by
    intro x n m u v a he ha
    cases hu:S.output x n u with
    | none => simp [hu] at ha
    | some g =>
      have hg:f x g=a:=by simpa [hu] using ha
      rw [S.stable x he hu]
      simpa using hg

variable [Fintype A][Nonempty A]

/-- One ordinary uniform base output label; both local shifts of that
label are calculated by the literal finite common-order program. -/
def labelProtocol {G:Subgroup (Equiv.Perm A)}
    (P:SyncProgram q G G X Y)(ρ:X → Equiv.Perm A)(σ:Y → Equiv.Perm A)(o:A):
    GProtocol (constantSizes q) X Y A :=
  ⟨mapLocal (compileA P) (fun x g => (ρ x).symm (g.val o)),
   mapLocal (compileB P) (fun y h => (σ y).symm (h.val o))⟩

def uniformOuter (A:Type)[Fintype A]:OuterMeasure A :=
  ((Fintype.card A:ℝ≥0∞)⁻¹) • OuterMeasure.sum OuterMeasure.dirac

lemma uniformOuter_formula (s:Set A):
    uniformOuter A s=(Fintype.card A:ℝ≥0∞)⁻¹*
      ∑ o:A,if o∈s then 1 else 0 := by
  classical
  simp [uniformOuter,smul_apply,smul_eq_mul,OuterMeasure.sum_apply,OuterMeasure.dirac_apply,
    tsum_fintype,Set.indicator_apply]

lemma uniformOuter_univ:uniformOuter A Set.univ=1 := by
  rw [uniformOuter_formula]
  simp only [Set.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  apply ENNReal.inv_mul_cancel
  · exact_mod_cast Fintype.card_ne_zero
  · exact ENNReal.natCast_ne_top _

lemma uniformOuter_single (a:A):
    uniformOuter A {a}=1/(Fintype.card A:ℝ≥0∞) := by
  classical
  rw [uniformOuter_formula]
  simp

/-- There is a unique shared label inducing any specified supported
pair, on every actual resource prefix after the fixed program ends. -/
theorem label_event_after {G:Subgroup (Equiv.Perm A)}
    (P:SyncProgram q G G X Y)(f:X → Y → G)(hP:GroupSupport P f)
    (ρ:X → Equiv.Perm A)(σ:Y → Equiv.Perm A)(π:X → Y → Equiv.Perm A)
    (hf:∀ x y,(f x y).val*ρ x=σ y*π x y)
    (x:X)(y:Y)(n:ℕ)(hn:P.length≤n)(w:History (constantSizes q) n)(a b:A):
    uniformOuter A {o | (labelProtocol P ρ σ o).alice.output x n w=some a∧
      (labelProtocol P ρ σ o).bob.output y n
        ((gMap (labelProtocol P ρ σ o) x y).apply n w)=some b}=
      gTarget π x y a b := by
  classical
  obtain ⟨g,h,hg,hh,hrel⟩:=compiled_after P f hP x y n hn w
  have hperm:(σ y)⁻¹*h.val=π x y*(ρ x)⁻¹*g.val:=by
    have he:(f x y).val=(σ y*π x y)*(ρ x)⁻¹:=eq_mul_inv_iff_mul_eq.mpr (hf x y)
    rw [hrel]
    change (σ y)⁻¹*((f x y).val*g.val)=_
    rw [he]
    simp [mul_assoc]
  have hlabel(o:A):(σ y).symm (h.val o)=π x y ((ρ x).symm (g.val o)):=
    congrArg (fun u:Equiv.Perm A => u o) hperm
  have hA(o:A): (ρ x).symm (g.val o)=a↔o=g.val.symm (ρ x a):=by
    constructor
    · intro he
      apply g.val.injective
      simpa using congrArg (ρ x) he
    · intro he
      rw [he,g.val.apply_symm_apply,(ρ x).symm_apply_apply]
  let E:Set A:={o | (labelProtocol P ρ σ o).alice.output x n w=some a∧
      (labelProtocol P ρ σ o).bob.output y n
        ((gMap (labelProtocol P ρ σ o) x y).apply n w)=some b}
  have hE(o:A):o∈E↔((ρ x).symm (g.val o)=a∧π x y a=b):=by
    change ((compileProtocol P).alice.output x n w).map
      (fun v => (ρ x).symm (v.val o))=some a∧
      ((compileProtocol P).bob.output y n ((gMap (compileProtocol P) x y).apply n w)).map
      (fun v => (σ y).symm (v.val o))=some b ↔ _
    rw [hg,hh]
    simp only [Option.map_some,Option.some.injEq,hlabel]
    constructor
    · rintro ⟨ha,hb⟩;exact ⟨ha,by simpa [ha] using hb⟩
    · rintro ⟨ha,hb⟩;exact ⟨ha,by simpa [ha] using hb⟩
  change uniformOuter A E=gTarget π x y a b
  by_cases hb:b=π x y a
  · have he:E={g.val.symm (ρ x a)}:=by
      ext o
      simp [hE,hA,hb]
    rw [he,uniformOuter_single,gTarget,ite_eq_left hb]
  · have he:E=∅:=by
      ext o
      simp [hE,Ne.symm hb]
    rw [he,measure_empty,gTarget,ite_eq_right hb]

theorem labeled_mass_after {G:Subgroup (Equiv.Perm A)}
    (P:SyncProgram q G G X Y)(f:X → Y → G)(hP:GroupSupport P f)
    (ρ:X → Equiv.Perm A)(σ:Y → Equiv.Perm A)(π:X → Y → Equiv.Perm A)
    (hf:∀ x y,(f x y).val*ρ x=σ y*π x y)
    (x:X)(y:Y)(n:ℕ)(hn:P.length≤n)(a b:A):
    gPairMass (uniformOuter A) (labelProtocol P ρ σ) x y n a b=
      gTarget π x y a b := by
  classical
  unfold gPairMass tapeEventMass
  simp_rw [label_event_after P f hP ρ σ π hf x y n hn _ a b]
  rw [Finset.sum_const,Finset.card_univ,history_card,nsmul_eq_mul,mul_comm]
  apply ENNReal.mul_div_cancel_right
  · exact_mod_cast (capacity_pos (constantSizes q) n).ne'
  · exact ENNReal.natCast_ne_top _

theorem labeled_mass_before {G:Subgroup (Equiv.Perm A)}
    (P:SyncProgram q G G X Y)(ρ:X → Equiv.Perm A)(σ:Y → Equiv.Perm A)
    (x:X)(y:Y)(n:ℕ)(hn:n<P.length)(a b:A):
    gPairMass (uniformOuter A) (labelProtocol P ρ σ) x y n a b=0 := by
  classical
  unfold gPairMass tapeEventMass
  have h(w:History (constantSizes q) n):
      {o:A | (labelProtocol P ρ σ o).alice.output x n w=some a∧
      (labelProtocol P ρ σ o).bob.output y n
        ((gMap (labelProtocol P ρ σ o) x y).apply n w)=some b}=∅:=by
    ext o
    have he: (compileA P).output x n w=none:=(compiled_before P x y n hn w).1
    simp [labelProtocol,mapLocal,he]
  simp [h]

theorem labeled_left_AS {G:Subgroup (Equiv.Perm A)}
    (P:SyncProgram q G G X Y)(f:X → Y → G)(hP:GroupSupport P f)
    (ρ:X → Equiv.Perm A)(σ:Y → Equiv.Perm A)(y0:Y):
    gTapeAS (uniformOuter A) (fun o => (labelProtocol P ρ σ o).alice) := by
  intro x n ε hε
  let m:=max n P.length
  have hm:P.length≤m:=le_max_right _ _
  refine ⟨m,le_max_left _ _,?_⟩
  have h(o:A)(w:History (constantSizes q) m):
      gHalt (labelProtocol P ρ σ o).alice x m w:=by
    obtain ⟨g,h,hg,hh,hrel⟩:=compiled_after P f hP x y0 m hm w
    refine ⟨(ρ x).symm (g.val o),?_⟩
    change ((compileProtocol P).alice.output x m w).map
      (fun v => (ρ x).symm (v.val o))=some _
    rw [hg];rfl
  unfold gDeficit tapeEventMass
  simpa [h] using hε

theorem labeled_right_AS {G:Subgroup (Equiv.Perm A)}
    (P:SyncProgram q G G X Y)(f:X → Y → G)(hP:GroupSupport P f)
    (ρ:X → Equiv.Perm A)(σ:Y → Equiv.Perm A)(x0:X):
    gTapeAS (uniformOuter A) (fun o => (labelProtocol P ρ σ o).bob) := by
  intro y n ε hε
  let m:=max n P.length
  have hm:P.length≤m:=le_max_right _ _
  refine ⟨m,le_max_left _ _,?_⟩
  have h(o:A)(w:History (constantSizes q) m):
      gHalt (labelProtocol P ρ σ o).bob y m w:=by
    let T:=gMap (compileProtocol P) x0 y
    let u:=T.symm.apply m w
    have hu:T.apply m u=w:=T.apply_symm_right w
    obtain ⟨g,h,hg,hh,hrel⟩:=compiled_after P f hP x0 y m hm u
    refine ⟨(σ y).symm (h.val o),?_⟩
    change ((compileProtocol P).bob.output y m w).map
      (fun v => (σ y).symm (v.val o))=some _
    change (compileProtocol P).bob.output y m (T.apply m u)=some h at hh
    rw [hu] at hh
    rw [hh];rfl
  unfold gDeficit tapeEventMass
  simpa [h] using hε

/-- Same literal tape model in both implications. No reinterpretation
of the finite syntax as a different allowed class is necessary. -/
theorem labeled_tape_exact {G:Subgroup (Equiv.Perm A)}
    (P:SyncProgram q G G X Y)(f:X → Y → G)(hP:GroupSupport P f)
    (ρ:X → Equiv.Perm A)(σ:Y → Equiv.Perm A)(π:X → Y → Equiv.Perm A)
    (hf:∀ x y,(f x y).val*ρ x=σ y*π x y)
    (x0:X)(y0:Y):
    gTapeExact (uniformOuter A) (labelProtocol P ρ σ) π := by
  refine ⟨labeled_left_AS P f hP ρ σ y0,labeled_right_AS P f hP ρ σ x0,?_⟩
  intro x y a b
  apply le_antisymm
  · apply iSup_le
    intro n
    by_cases hn:P.length≤n
    · rw [labeled_mass_after P f hP ρ σ π hf x y n hn a b]
    · rw [labeled_mass_before P ρ σ x y n (by omega) a b]
      exact zero_le
  · rw [←labeled_mass_after P f hP ρ σ π hf x y P.length le_rfl a b]
    exact le_iSup (fun n => gPairMass (uniformOuter A) (labelProtocol P ρ σ) x y n a b) P.length

#print axioms compiled_after
#print axioms labeled_tape_exact
end CommonMonodromy
