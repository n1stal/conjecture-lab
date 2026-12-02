module
public import ReducedMonoid
@[expose] public section
namespace LWWAlgebra
open Finset Submodule MonoidAlgebra Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {E:Type*} [Fintype E] [DecidableEq E] [LinearOrder E]

abbrev Grade (m:ℕ) := (Fin m→ℕ×ℕ)×ℕ

def degree (M:Matroid E){m:ℕ}(a:RawState E m):Grade m :=
  (fun i=>(rk M (a.1 i.castSucc),rk M (a.1 i.castSucc)+(a.2.1 i).card),a.2.2.card)

theorem degree_merge (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)(a b:RawState E m)
    (h:MergeOK M U m odd a b):degree M (rawMerge M a b)=degree M a+degree M b := by
  apply Prod.ext
  · funext i
    apply Prod.ext
    · exact h.2.1 i
    · change rk M ((rawMerge M a b).1 i.castSucc)+(a.2.1 i∪b.2.1 i).card =
        rk M (a.1 i.castSucc)+(a.2.1 i).card+(rk M (b.1 i.castSucc)+(b.2.1 i).card)
      rw [h.2.1 i,card_union_of_disjoint (h.2.2.1 i)]
      omega
  · exact card_union_of_disjoint h.2.2.2

theorem degree_unit (M:Matroid E)(U:Finset E)(m:ℕ):degree M (unitRaw M U m)=0 := by
  apply Prod.ext
  · funext i
    change (rk M (if i.castSucc=Fin.last m then U else cl M ∅),
      rk M (if i.castSucc=Fin.last m then U else cl M ∅)+(∅:Finset E).card)=(0,0)
    simp [Fin.castSucc_ne_last i]
  · rfl

variable (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)(hG:M.E=Set.univ)(hU:flat M U)
local notation "T" => ChainMonoid M U m odd hG hU
local notation "A" => Reduced T

def stateNonzeroEquiv : State M U m odd ≃ {a:T // a≠0} where
  toFun s:=⟨some s,by intro h; change some s=none at h; cases h⟩
  invFun a:=by
    let o:Option (State M U m odd):=a.val
    cases ho:o with
    | none =>
      exact False.elim (a.property (show a.val=(0:T) from ho))
    | some s=>exact s
  left_inv s:=by rfl
  right_inv a:=by
    rcases a with ⟨a,ha⟩
    change Option (State M U m odd) at a
    cases a with
    | none=>exact False.elim (ha rfl)
    | some s=>rfl

def chainBasis : Module.Basis (State M U m odd) ℚ A :=
  (actualReducedBasis T).reindex (stateNonzeroEquiv M U m odd hG hU).symm

def stateSymbol (s:State M U m odd):A :=
  (Ideal.Quotient.mkₐ ℚ (zeroIdeal T)) (MonoidAlgebra.single (some s:T) 1)

theorem chainBasis_apply (s:State M U m odd):
    chainBasis M U m odd hG hU s=stateSymbol M U m odd hG hU s := by
  unfold chainBasis actualReducedBasis
  rw [Module.Basis.reindex_apply,Module.Basis.mk_apply]
  rfl

theorem stateSymbol_mul (a b:State M U m odd):
    stateSymbol M U m odd hG hU a*stateSymbol M U m odd hG hU b=
    if h:MergeOK M U m odd a.val b.val then stateSymbol M U m odd hG hU ⟨rawMerge M a.val b.val,h.1⟩ else 0 := by
  unfold stateSymbol
  rw [←map_mul,@MonoidAlgebra.single_mul_single ℚ T _ _ (some a) (some b) 1 1,mul_one]
  change (Ideal.Quotient.mkₐ ℚ (zeroIdeal T)) (MonoidAlgebra.single (stateProduct M U m odd a b:T) 1)=_
  unfold stateProduct
  split
  · rfl
  · exact zeroSymbol_zero T 1

theorem stateSymbol_unit (h:odd=false∨flat M ∅):
    stateSymbol M U m odd hG hU ⟨unitRaw M U m,unit_valid M U hU m odd h⟩=1 := by
  unfold stateSymbol
  have he : (1:T)=some (⟨unitRaw M U m,unit_valid M U hU m odd h⟩:State M U m odd) := by
    change optUnit M U hU m odd=_
    exact dite_eq_left h
  rw [←he]
  change (Ideal.Quotient.mkₐ ℚ (zeroIdeal T)) (MonoidAlgebra.of ℚ T 1)=1
  rw [map_one,map_one]

theorem chainAlgebra_trivial_of_no_unit (h:¬(odd=false∨flat M ∅)):
    (1:A)=0 := by
  have he:(1:T)=0 := by
    change optUnit M U hU m odd=none
    exact dite_eq_right h
  have hh : (MonoidAlgebra.of ℚ T 1:MonoidAlgebra ℚ T)=MonoidAlgebra.single (0:T) 1 := by rw [he,MonoidAlgebra.of_apply]
  rw [←map_one (Ideal.Quotient.mkₐ ℚ (zeroIdeal T)),←map_one (MonoidAlgebra.of ℚ T),hh,zeroSymbol_zero]

#print axioms chainBasis
#print axioms stateSymbol_mul
end
end LWWAlgebra
