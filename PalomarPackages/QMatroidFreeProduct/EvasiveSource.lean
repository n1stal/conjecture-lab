module
public import EvasiveEquivalence
public import Mathlib.FieldTheory.Finiteness
@[expose] public section
namespace QFreeProduct
noncomputable section
open Set Submodule Module LinearMap QMatroidConnectivity
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[hF:Field F][hK:Field K]
variable {E1 E2:Type*}[hE1:Fintype E1][hDec1:DecidableEq E1][hE2:Fintype E2][hDec2:DecidableEq E2]
variable {n1 n2:ℕ}
variable (f:F→+*K)(a:E1→Fin n1→K)(b:E2→Fin n2→K)(T:E2→Fin n1→K)

theorem uniform_factor_injective {E:Type*}[Fintype E][DecidableEq E]{r:ℕ}
    (v:E→Fin r→K)(hr:0<r)(h:∀U,representedRank f v U=uniformRank r U) :
    Function.Injective (factorSemilinear f v) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  change factorSemilinear f v x=0 at hx
  by_contra hn
  have hn':x≠0:=hn
  have H:=h (F ∙ x)
  change finrank K (span K (factorSemilinear f v '' ((F ∙ x : Submodule F (E→F)):Set _))) =
    min r (finrank F (F ∙ x)) at H
  rw [semilinear_span_image f (factorSemilinear f v),Set.image_singleton,hx,span_zero_singleton,
    finrank_bot,finrank_span_singleton hn',min_eq_right (by omega)] at H
  omega

theorem uniform_block_injective
    (hn1:0<n1)(hn2:0<n2)
    (h1:∀U,representedRank f a U=uniformRank n1 U)
    (h2:∀U,representedRank f b U=uniformRank n2 U) :
    Function.Injective (blockSemilinear f a b T) := by
  have ha:=uniform_factor_injective f a hn1 h1
  have hb:=uniform_factor_injective f b hn2 h2
  intro x y h
  have h₂ : x.2=y.2 := hb (congrArg Prod.snd h)
  apply Prod.ext _ h₂
  apply ha
  have h₁:=congrArg Prod.fst h
  change factorSemilinear f a x.1+factorSemilinear f T x.2=
    factorSemilinear f a y.1+factorSemilinear f T y.2 at h₁
  rw [h₂] at h₁
  exact add_right_cancel h₁

/-- The actual q-system formed by the two fixed factor matrices and an
off-diagonal block: the image of all points of the base-field ground space. -/
def qSystemImage : Set ((Fin n1→K)×(Fin n2→K)) :=
  range (blockImage f a b T)

/-- The source's evasiveness condition, in its equivalent finite-cardinality
form: every K-hyperplane H avoiding the distinguished left K-subspace meets
the q-system in at most q^(k−1) vectors. -/
def EvasiveQSystem [hFiniteF:Fintype F] : Prop :=
  ∀H:Submodule K ((Fin n1→K)×(Fin n2→K)),
    finrank K H+1=n1+n2 →
    ¬leftAmbient (K:=K) (n1:=n1) (n2:=n2)≤H →
      ((H:Set _) ∩ qSystemImage f a b T).ncard ≤ (Fintype.card F)^(n1+n2-1)

theorem qsystem_intersection_card [hFiniteF:Fintype F]
    (hi:Function.Injective (blockSemilinear f a b T))
    (H:Submodule K ((Fin n1→K)×(Fin n2→K))) :
    ((H:Set _) ∩ qSystemImage f a b T).ncard =
      (Fintype.card F)^finrank F (H.comap (blockSemilinear f a b T)) := by
  classical
  let G:=blockSemilinear f a b T
  let U:=H.comap G
  let S: Set ((Fin n1→K)×(Fin n2→K)) := (H:Set _) ∩ qSystemImage f a b T
  let φ : U→S:=fun x=>⟨G x.val,x.property,⟨x.val,rfl⟩⟩
  have hφi : Function.Injective φ := by
    intro x y h
    apply Subtype.ext
    exact hi (congrArg Subtype.val h)
  have hφs : Function.Surjective φ := by
    intro y
    obtain ⟨v,hv⟩ := y.property.2
    have hv':G v∈H := by
      change blockImage f a b T v∈H
      rw [hv]
      exact y.property.1
    refine ⟨⟨v,hv'⟩,Subtype.ext hv⟩
  let e:=Equiv.ofBijective φ ⟨hφi,hφs⟩
  let : Fintype U:=Fintype.ofFinite U
  let : Finite S:=Finite.of_surjective φ hφs
  let : Fintype S:=Fintype.ofFinite S
  change S.ncard=(Fintype.card F)^finrank F U
  rw [Set.ncard_eq_toFinset_card',Set.toFinset_card,←Fintype.card_congr e,
    Module.card_eq_pow_finrank (K:=F)]

theorem evasive_qSystem_iff_preimage [hFiniteF:Fintype F]
    (hpos:0<n1+n2)(hi:Function.Injective (blockSemilinear f a b T)) :
    EvasiveQSystem f a b T ↔ EvasivePreimage f a b T := by
  unfold EvasiveQSystem EvasivePreimage
  have hbase:1<Fintype.card F:=Fintype.one_lt_card
  constructor
  · intro h H hH hE
    have hh:=h H hH hE
    rw [qsystem_intersection_card f a b T hi H,Nat.pow_le_pow_iff_right hbase] at hh
    omega
  · intro h H hH hE
    have hh:=h H hH hE
    rw [qsystem_intersection_card f a b T hi H,Nat.pow_le_pow_iff_right hbase]
    omega

/-- Alfarano--Byrne--Fulcher, §6(3): the evasiveness necessary condition of
Theorem 85 (published EJC version) is also sufficient, over the very same
field and for arbitrary ranks of the uniform factor representations. -/
theorem evasive_uniform_free_product_iff [hFiniteF:Fintype F]
    (hn1:0<n1)(hn2:0<n2)
    (hfull1:n1≤Fintype.card E1)(hfull2:n2≤Fintype.card E2)
    (h1:∀U,representedRank f a U=uniformRank n1 U)
    (h2:∀U,representedRank f b U=uniformRank n2 U) :
    EvasiveQSystem f a b T ↔
      ∀U:Submodule F ((E1→F)×(E2→F)),
        blockRank f a b T U=freeRank (uniformRank n1) (uniformRank n2) U := by
  rw [evasive_qSystem_iff_preimage f a b T (by omega) (uniform_block_injective f a b T hn1 hn2 h1 h2)]
  exact uniform_evasive_iff f a b T h1 h2 hfull1 hfull2

#print axioms evasive_uniform_free_product_iff
end
end QFreeProduct
