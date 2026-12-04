module
public import CausalProof.TriangularGroup
public import CausalProof.BoxTape

@[expose] public section
noncomputable section

namespace CommonMonodromy
open SameOrderBox
open PrefixShift
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

abbrev GInputs (d:ℕ → ℕ)(X:Type*) := X → (n:ℕ) → History d n → Bool

/-- Arbitrary finite external input alphabet and common fixed resource
order, with stable local stopping and arbitrary adaptive local inputs. -/
structure GLocal (d:ℕ → ℕ)(X A:Type*) where
  input:GInputs d X
  output:X → (n:ℕ) → History d n → Option A
  stable:∀ x {n m:ℕ}{u:History d n}{v:History d m}{a:A},
    Extends d n m u v → output x n u=some a → output x m v=some a

structure GProtocol (d:ℕ → ℕ)(X Y A:Type*) where
  alice:GLocal d X A
  bob:GLocal d Y A

/-- Literal recursive same-order modular coupling of local histories. -/
def gWire (d:ℕ → ℕ){X Y:Type*}(f:GInputs d X)(g:GInputs d Y)(x:X)(y:Y):
    (n:ℕ) → Shift d n
  | 0 => ()
  | n+1 => let T:=gWire d f g x y n
    (T,fun a => bitProduct (f x n a) (g y n (run d T a)) (d n))

def gMap {d:ℕ → ℕ}{X Y A:Type*}(P:GProtocol d X Y A)(x:X)(y:Y):PrefixShift d where
  map:=gWire d P.alice.input P.bob.input x y
  compatible:=by intro n a b;rfl

def gHalt {d:ℕ → ℕ}{X A:Type*}(S:GLocal d X A)(x:X)(n:ℕ)(a:History d n):Prop :=
  ∃ v,S.output x n a=some v

def gDense {d:ℕ → ℕ}{X A:Type*}(S:GLocal d X A):Prop :=
  ∀ x n (a:History d n),∃ (m:ℕ)(b:History d m),
    Extends d n m a b ∧ gHalt S x m b

def gDensePred {d:ℕ → ℕ}{X A:Type*}(S:GLocal d X A)(h:gDense S)(x:X):
    DensePredicate d where
  holds:=gHalt S x
  persistent:=by
    intro n m a b hab hh
    obtain ⟨v,hv⟩:=hh
    exact ⟨v,S.stable x hab hv⟩
  dense:=h x

variable {d:ℕ → ℕ}{X Y A:Type*}

def Legal (P:GProtocol d X Y A)(π:X → Y → Equiv.Perm A):Prop :=
  ∀ x y n (u:History d n)(a b:A),
    P.alice.output x n u=some a → 
    P.bob.output y n ((gMap P x y).apply n u)=some b → b=π x y a

/-- Gauge-normalization is only a change of local names at each setting. -/
def normalize (π:X → Y → Equiv.Perm A)(x0:X)(y0:Y)(x:X)(y:Y):Equiv.Perm A :=
  (π x0 y)⁻¹ * π x y * (π x y0)⁻¹ * π x0 y0

lemma normalize_row (π:X → Y → Equiv.Perm A)(x0:X)(y0:Y)(y:Y):
    normalize π x0 y0 x0 y=1 := by simp [normalize]

lemma normalize_col (π:X → Y → Equiv.Perm A)(x0:X)(y0:Y)(x:X):
    normalize π x0 y0 x y0=1 := by simp [normalize,mul_assoc]

def Normalized (π:X → Y → Equiv.Perm A)(x0:X)(y0:Y):Prop :=
  (∀ y,π x0 y=1) ∧ (∀ x,π x y0=1)

def relabelLocal {I:Type*}(S:GLocal d I A)(ρ:I → Equiv.Perm A):GLocal d I A where
  input:=S.input
  output x n a:=(S.output x n a).map (ρ x)
  stable:=by
    intro x n m a b v hab h
    cases he:S.output x n a with
    | none => simp [he] at h
    | some z => 
      have hz:ρ x z=v:=by simpa [he] using h
      rw [S.stable x hab he]
      simpa using hz

def gaugeProtocol (P:GProtocol d X Y A)(π:X → Y → Equiv.Perm A)(x0:X)(y0:Y):
    GProtocol d X Y A where
  alice:=relabelLocal P.alice (fun x => (π x0 y0)⁻¹ * π x y0)
  bob:=relabelLocal P.bob (fun y => (π x0 y)⁻¹)

/-- Four-input context walk for an arbitrary rectangular permutation table. -/
def walkB0 (P:GProtocol d X Y A)(x0:X)(y0:Y):PrefixShift d := gMap P x0 y0
def walkAX (P:GProtocol d X Y A)(x0:X)(y0:Y)(x:X):PrefixShift d :=
  thenMap (gMap P x y0).symm (walkB0 P x0 y0)
def walkBY (P:GProtocol d X Y A)(x0:X)(y0:Y)(x:X)(y:Y):PrefixShift d :=
  thenMap (gMap P x y) (walkAX P x0 y0 x)
def gLoop (P:GProtocol d X Y A)(x0:X)(y0:Y)(x:X)(y:Y):PrefixShift d :=
  thenMap (gMap P x0 y).symm (walkBY P x0 y0 x y)

/-- A compatible history automorphism respects a permutation of the
base Alice labels whenever both finite endpoint histories have stopped. -/
def Respects (P:GProtocol d X Y A)(x0:X)(T:PrefixShift d)(σ:Equiv.Perm A):Prop :=
  ∀ n (u:History d n)(a b:A),
    P.alice.output x0 n u=some a → 
    P.alice.output x0 n (T.apply n u)=some b → b=σ a

lemma respects_one (P:GProtocol d X Y A)(x0:X):
    Respects P x0 (ident d) 1 := by
  intro n u a b ha hb
  rw [apply_ident] at hb
  exact Option.some.inj (hb.symm.trans ha)

lemma respects_inv (P:GProtocol d X Y A)(x0:X){T:PrefixShift d}{σ:Equiv.Perm A}
    (h:Respects P x0 T σ):Respects P x0 T.symm σ⁻¹ := by
  intro n u a b ha hb
  have hh:=h n (T.symm.apply n u) b a hb (by rwa [apply_symm_right])
  exact (σ.symm_apply_apply b).symm.trans (congrArg σ.symm hh.symm)

lemma respects_mul (P:GProtocol d X Y A)(x0:X)(hA:gDense P.alice)
    {S T:PrefixShift d}{σ τ:Equiv.Perm A}
    (hS:Respects P x0 S σ)(hT:Respects P x0 T τ):
    Respects P x0 (thenMap S T) (σ*τ) := by
  intro n u a b ha hb
  obtain ⟨m,w,hw,c,hc⟩:=hA x0 n (T.apply n u)
  let v:=T.symm.apply m w
  have huv:Extends d n m u v:=by
    have h:=T.symm.apply_extends hw
    rwa [apply_symm_left] at h
  have h1:=P.alice.stable x0 huv ha
  have h2:=P.alice.stable x0 (S.apply_extends hw)
    (by rwa [←apply_thenMap])
  have hmid:T.apply m v=w:=T.apply_symm_right w
  have e1:=hT m v a c h1 (by rwa [hmid])
  have e2:=hS m w c b hc h2
  exact e2.trans (congrArg σ e1)

/-- Dense local stopping makes the four-input loops obey the normalized
target permutations at every pair of halted endpoint cylinders. -/
theorem loop_respects (P:GProtocol d X Y A)(π:X → Y → Equiv.Perm A)
    (x0:X)(y0:Y)(hn:Normalized π x0 y0)
    (hA:gDense P.alice)(hB:gDense P.bob)(hP:Legal P π)(x:X)(y:Y):
    Respects P x0 (gLoop P x0 y0 x y) (π x y) := by
  intro n u a b ha hb
  let C: DensePredicate d :=
    DensePredicate.and ((gDensePred P.bob hB y0).pull (walkB0 P x0 y0))
      (DensePredicate.and ((gDensePred P.alice hA x).pull (walkAX P x0 y0 x))
        ((gDensePred P.bob hB y).pull (walkBY P x0 y0 x y)))
  obtain ⟨m,v,huv,hc⟩:=C.dense n u
  change gHalt P.bob y0 m ((walkB0 P x0 y0).apply m v) ∧
    gHalt P.alice x m ((walkAX P x0 y0 x).apply m v) ∧
    gHalt P.bob y m ((walkBY P x0 y0 x y).apply m v) at hc
  obtain ⟨⟨b0,hb0⟩,⟨ax,hax⟩,⟨byy,hby⟩⟩:=hc
  have h0:=P.alice.stable x0 huv ha
  have hend:=P.alice.stable x0 ((gLoop P x0 y0 x y).apply_extends huv) hb
  have e00:=hP x0 y0 m v a b0 h0 hb0
  have hx0:(gMap P x y0).apply m ((walkAX P x0 y0 x).apply m v)=
      (walkB0 P x0 y0).apply m v:=by simp [walkAX,apply_thenMap]
  have ex0:=hP x y0 m _ ax b0 hax (by rwa [hx0])
  have exy:=hP x y m _ ax byy hax (by simpa [walkBY,apply_thenMap] using hby)
  have h0y:(gMap P x0 y).apply m ((gLoop P x0 y0 x y).apply m v)=
      (walkBY P x0 y0 x y).apply m v:=by simp [gLoop,apply_thenMap]
  have e0y:=hP x0 y m _ b byy hend (by rwa [h0y])
  rw [hn.2 x0] at e00
  rw [hn.2 x] at ex0
  rw [hn.1 y] at e0y
  change b0=a at e00
  change b0=ax at ex0
  change byy=b at e0y
  rw [←e0y,exy,←ex0,e00]

/-- The paired finite prefix representation and target-label action
are closed together under multiplication and inverse. This avoids
assuming a globally defined infinite-output function at exceptional
nonhalting tapes. -/
def respectingPairs (P:GProtocol d X Y A)(x0:X)(hA:gDense P.alice)
    (n:ℕ):Subgroup (triangle d n × Equiv.Perm A) where
  carrier:={p | ∃T:PrefixShift d,ofShift d (T.map n)=p.1 ∧ Respects P x0 T p.2}
  one_mem':=⟨ident d,Subtype.ext (shiftPerm_one d n),respects_one P x0⟩
  mul_mem':=by
    rintro ⟨p,σ⟩ ⟨r,τ⟩ ⟨S,hs,hσ⟩ ⟨T,ht,hτ⟩
    refine ⟨thenMap S T,?_,respects_mul P x0 hA hσ hτ⟩
    change ofShift d (comp d (S.map n) (T.map n))=p*r
    change ofShift d (S.map n)=p at hs
    change ofShift d (T.map n)=r at ht
    rw [←hs,←ht]
    exact Subtype.ext (shiftPerm_mul d _ _)
  inv_mem':=by
    rintro ⟨p,σ⟩ ⟨T,hT,hσ⟩
    refine ⟨T.symm,?_,respects_inv P x0 hσ⟩
    change ofShift d (inverse d (T.map n))=p⁻¹
    change ofShift d (T.map n)=p at hT
    rw [←hT]
    exact Subtype.ext (shiftPerm_inv d _)

/-- A respecting pair with trivial prefix action fixes the actual
base label of every halted cylinder at that level. -/
theorem pair_kernel_fixes (P:GProtocol d X Y A)(x0:X)(hA:gDense P.alice)
    {n:ℕ}(s:History d n)(a:A)(ha:P.alice.output x0 n s=some a)
    (σ:Equiv.Perm A)(hp:((1:triangle d n),σ)∈respectingPairs P x0 hA n):
    σ a=a := by
  obtain ⟨T,hT,hσ⟩:=hp
  have ht:T.apply n s=s:=by
    have hh:=congrArg (fun p:triangle d n => p.val s) hT
    exact hh
  have hb:=hσ n s a a ha (by rwa [ht])
  exact hb.symm

#print axioms loop_respects
#print axioms pair_kernel_fixes
end CommonMonodromy
