module
public import ProgramTapeBridge
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace CrossedAffine
open CommonMonodromy SameOrderBox
open scoped BigOperators
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

local instance (p:Prop):Decidable p:=Classical.propDecidable p

variable {q:ℕ}[NeZero q]{A X Y:Type}[AddCommGroup A]

/-- Actual local output of a compiled same-order program at its full
length, on that party's local resource history only. -/
def leftData (P:SyncProgram q (Multiplicative A) (Multiplicative A) X Y)
    (x:X)(w:History (constantSizes q) P.length):A :=
  Multiplicative.toAdd (((compileProtocol P).alice.output x P.length w).getD 1)

def rightData (P:SyncProgram q (Multiplicative A) (Multiplicative A) X Y)
    (y:Y)(w:History (constantSizes q) P.length):A :=
  Multiplicative.toAdd (((compileProtocol P).bob.output y P.length w).getD 1)

def pairWire (P:SyncProgram q (Multiplicative A) (Multiplicative A) X Y)
    (x:X)(y:Y):PrefixShift (constantSizes q) :=
  gMap (compileProtocol P) x y

theorem support_data (P:SyncProgram q (Multiplicative A) (Multiplicative A) X Y)
    (f:X → Y → A)
    (hP:GroupSupport P (fun x y => Multiplicative.ofAdd (f x y)))
    (x:X)(y:Y)(w:History (constantSizes q) P.length):
    rightData P y ((pairWire P x y).apply P.length w)=f x y+leftData P x w := by
  obtain ⟨a,b,ha,hb,he⟩:=compiled_after P
    (fun x y => Multiplicative.ofAdd (f x y)) hP x y P.length le_rfl w
  unfold rightData leftData pairWire
  rw [ha,hb]
  change Multiplicative.toAdd b=f x y+Multiplicative.toAdd a
  rw [he]
  rfl

/-- Two actual groups of independent resource labels. Alice runs the
U half first, then her V half. Bob runs the V half first, then his
U half. Each half is an actual compiled finite local program and
contains only common-internal-order modular queries. -/
structure Circuit (q:ℕ)(A X Y:Type)[AddCommGroup A] where
  U:SyncProgram q (Multiplicative A) (Multiplicative A) X (Y×A)
  V:SyncProgram q (Multiplicative A) (Multiplicative A) (X×A) Y

abbrev HistU (C:Circuit q A X Y) := History (constantSizes q) C.U.length
abbrev HistV (C:Circuit q A X Y) := History (constantSizes q) C.V.length

/-- Independent shared group masks are added to both ends of each
batch. The early output is local and already uniform under the mask. -/
def earlyU (C:Circuit q A X Y)(x:X)(α:HistU C)(m:A):A :=
  leftData C.U x α+m

def earlyV (C:Circuit q A X Y)(y:Y)(β:HistV C)(m:A):A :=
  rightData C.V y β+m

def aliceLateHistory (C:Circuit q A X Y)(x:X)(y:Y)
    (α:HistU C)(β:HistV C)(m:A):HistV C :=
  (pairWire C.V (x,earlyU C x α m) y).symm.apply C.V.length β

def bobLateHistory (C:Circuit q A X Y)(x:X)(y:Y)
    (α:HistU C)(β:HistV C)(m:A):HistU C :=
  (pairWire C.U x (y,earlyV C y β m)).apply C.U.length α

/-- The two independently uniform early histories give bijections to
the two full labelled local transcripts separately. Thus the joint
counting below is the literal no-communication crossed execution. -/
def aliceTapeEquiv (C:Circuit q A X Y)(x:X)(y:Y)(m:A):
    HistU C×HistV C≃HistU C×HistV C where
  toFun p:=(p.1,aliceLateHistory C x y p.1 p.2 m)
  invFun p:=(p.1,(pairWire C.V (x,earlyU C x p.1 m) y).apply C.V.length p.2)
  left_inv p:=by
    rcases p with ⟨u,v⟩
    simp [aliceLateHistory,PrefixShift.apply_symm_right]
  right_inv p:=by
    rcases p with ⟨u,v⟩
    simp [aliceLateHistory,PrefixShift.apply_symm_left]

def bobTapeEquiv (C:Circuit q A X Y)(x:X)(y:Y)(m:A):
    HistU C×HistV C≃HistU C×HistV C where
  toFun p:=(bobLateHistory C x y p.1 p.2 m,p.2)
  invFun p:=((pairWire C.U x (y,earlyV C y p.2 m)).symm.apply C.U.length p.1,p.2)
  left_inv p:=by
    rcases p with ⟨u,v⟩
    simp [bobLateHistory,PrefixShift.apply_symm_left]
  right_inv p:=by
    rcases p with ⟨u,v⟩
    simp [bobLateHistory,PrefixShift.apply_symm_right]

/-- Actual outputs: Alice's late V output and Bob's late U output.
The two independent uniform early histories determine their paired
late histories using the literal modular recursion and its inverse. -/
def run (C:Circuit q A X Y)(x:X)(y:Y)
    (α:HistU C)(β:HistV C)(mU mV:A):A×A :=
  (leftData C.V (x,earlyU C x α mU)
      (aliceLateHistory C x y α β mU)+mV,
   rightData C.U (y,earlyV C y β mV)
      (bobLateHistory C x y α β mV)+mU)

def ShiftSupport (C:Circuit q A X Y)(L:X → Y → A≃+A)(t:X → Y → A):Prop :=
  GroupSupport C.U (fun x yv => Multiplicative.ofAdd (L x yv.1 yv.2+t x yv.1)) ∧
  GroupSupport C.V (fun xu y => Multiplicative.ofAdd (-(L xu.1 y).symm xu.2))

/-- Exact algebraic cancellation on every actual resource tape,
with no successful-event restriction or postselection. -/
theorem run_formula (C:Circuit q A X Y)(L:X → Y → A≃+A)(t:X → Y → A)
    (hC:ShiftSupport C L t)(x:X)(y:Y)
    (α:HistU C)(β:HistV C)(mU mV:A):
    (run C x y α β mU mV).1=
      earlyV C y β mV+(L x y).symm (earlyU C x α mU) ∧
    (run C x y α β mU mV).2=L x y (run C x y α β mU mV).1+t x y := by
  let u:=earlyU C x α mU
  let v:=earlyV C y β mV
  let w:=leftData C.V (x,u) (aliceLateHistory C x y α β mU)+mV
  let z:=rightData C.U (y,v) (bobLateHistory C x y α β mV)+mU
  have hU:=support_data C.U (fun x yv => L x yv.1 yv.2+t x yv.1)
    hC.1 x (y,v) α
  change rightData C.U (y,v) (bobLateHistory C x y α β mV)=
    (L x y v+t x y)+leftData C.U x α at hU
  have hz:z=u+L x y v+t x y:=by
    dsimp only [z,u,earlyU]
    rw [hU]
    abel
  have hV:=support_data C.V (fun xu y => -(L xu.1 y).symm xu.2)
    hC.2 (x,u) y (aliceLateHistory C x y α β mU)
  have hpair:(pairWire C.V (x,u) y).apply C.V.length
      (aliceLateHistory C x y α β mU)=β:=by
    exact PrefixShift.apply_symm_right _ _
  rw [hpair] at hV
  change rightData C.V y β=-(L x y).symm u+
    leftData C.V (x,u) (aliceLateHistory C x y α β mU) at hV
  have hw:w=v+(L x y).symm u:=by
    dsimp only [w,v,earlyV]
    rw [hV]
    abel
  change w=v+(L x y).symm u∧z=L x y w+t x y
  refine ⟨hw,?_⟩
  rw [hz,hw,map_add,(L x y).apply_symm_apply]
  abel

variable [Fintype A]

/-- Exact independent early resource histories and independent
ordinary shared batch masks, all finite and uniform. -/
def law (C:Circuit q A X Y)(x:X)(y:Y)(a b:A):ℚ :=
  (∑ α:HistU C,∑ β:HistV C,∑ mU:A,∑ mV:A,
    if run C x y α β mU mV=(a,b) then (1:ℚ) else 0) /
  ((Fintype.card (HistU C):ℚ)*Fintype.card (HistV C)*
    Fintype.card A*Fintype.card A)

theorem law_exact (C:Circuit q A X Y)(L:X → Y → A≃+A)(t:X → Y → A)
    (hC:ShiftSupport C L t)(x:X)(y:Y)(a b:A):
    law C x y a b=if b=L x y a+t x y then 1/(Fintype.card A:ℚ) else 0 := by
  classical
  have hs (α:HistU C)(β:HistV C)(mU:A):
      (∑ mV:A,if run C x y α β mU mV=(a,b) then (1:ℚ) else 0)=
      if b=L x y a+t x y then 1 else 0 := by
    let c:=rightData C.V y β+(L x y).symm (earlyU C x α mU)
    let m:=a-c
    have hfirst (mV:A):(run C x y α β mU mV).1=c+mV:=by
      have he:=(run_formula C L t hC x y α β mU mV).1
      rw [he]
      unfold c earlyV
      abel
    have hsecond (mV:A):(run C x y α β mU mV).2=
        L x y (c+mV)+t x y := by
      rw [(run_formula C L t hC x y α β mU mV).2,hfirst]
    have hef (mV:A):run C x y α β mU mV=(a,b)↔
        mV=m∧b=L x y a+t x y:=by
      constructor
      · intro h
        have ha: c+mV=a:=(hfirst mV).symm.trans (congrArg Prod.fst h)
        have hb:=congrArg Prod.snd h
        rw [hsecond,ha] at hb
        exact ⟨by dsimp [m];rw [←ha];abel,hb.symm⟩
      · rintro ⟨rfl,rfl⟩
        have he:c+m=a:=by dsimp [m];abel
        apply Prod.ext
        · rw [hfirst,he]
        · rw [hsecond,he]
    simp_rw [hef]
    rw [Finset.sum_eq_single m]
    · simp
    · intro mV _ hne;simp [hne]
    · simp
  unfold law
  simp_rw [hs]
  have hU:(Fintype.card (HistU C):ℚ)≠0:=by
    rw [show Fintype.card (HistU C)=capacity (constantSizes q) C.U.length from history_card _ _]
    exact_mod_cast (capacity_pos (constantSizes q) C.U.length).ne'
  have hV:(Fintype.card (HistV C):ℚ)≠0:=by
    rw [show Fintype.card (HistV C)=capacity (constantSizes q) C.V.length from history_card _ _]
    exact_mod_cast (capacity_pos (constantSizes q) C.V.length).ne'
  have hA:(Fintype.card A:ℚ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  by_cases he:b=L x y a+t x y
  · simp only [he,ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    field_simp [hU,hV,hA] <;> ring
  · simp [he]

/-- Arbitrary affine permutation tables on a finite q-smooth abelian
group admit one bounded crossed program. It is not a common-order
program and does not use success-conditioned rounds. -/
theorem affine_finite_crossed (hq:2≤q)[Fintype X][Fintype Y]
    (hcard:∃ k:ℕ,Nat.card A∣q^k)(L:X → Y → A≃+A)(t:X → Y → A):
    ∃ C:Circuit q A X Y,ShiftSupport C L t∧
      ∀ x y a b,law C x y a b=
        if b=L x y a+t x y then 1/(Fintype.card A:ℚ) else 0 := by
  classical
  letI : Fintype (Multiplicative A):=by change Fintype A;infer_instance
  have hm:∃ k:ℕ,Nat.card (Multiplicative A)∣q^k:=hcard
  obtain ⟨U,hU⟩:=abelian_support hq hm
    (fun x:X => fun yv:Y×A => Multiplicative.ofAdd (L x yv.1 yv.2+t x yv.1))
  obtain ⟨V,hV⟩:=abelian_support hq hm
    (fun xu:X×A => fun y:Y => Multiplicative.ofAdd (-(L xu.1 y).symm xu.2))
  let C:Circuit q A X Y:=⟨U,V⟩
  have hC:ShiftSupport C L t:=⟨hU,hV⟩
  exact ⟨C,hC,law_exact C L t hC⟩

#print axioms run_formula
#print axioms affine_finite_crossed
end CrossedAffine
