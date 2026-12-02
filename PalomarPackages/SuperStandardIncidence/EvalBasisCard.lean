module
public import EvalBasisLast
public import Mathlib.SetTheory.Cardinal.Finite
@[expose] public section
namespace SuperStandardIncidence
noncomputable section

def splitPredMap {n:ℕ}(F:Word (n+1)→Prop):
    ({x:Word n // F (Fin.snoc x false)} ⊕ {x:Word n // F (Fin.snoc x true)}) →
     {a:Word (n+1) // F a}
  | Sum.inl x => ⟨Fin.snoc x.val false,x.property⟩
  | Sum.inr x => ⟨Fin.snoc x.val true,x.property⟩

theorem splitPredMap_bij {n:ℕ}(F:Word (n+1)→Prop):
    Function.Bijective (splitPredMap F):=by
  constructor
  · intro x y h
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        have he:=congrArg (fun z=>Fin.init z.val) h
        simp [splitPredMap] at he
        exact congrArg Sum.inl (Subtype.ext he)
      | inr b =>
        have he:=congrArg (fun z=>z.val (Fin.last n)) h
        simp [splitPredMap] at he
    | inr a =>
      cases y with
      | inl b =>
        have he:=congrArg (fun z=>z.val (Fin.last n)) h
        simp [splitPredMap] at he
      | inr b =>
        have he:=congrArg (fun z=>Fin.init z.val) h
        simp [splitPredMap] at he
        exact congrArg Sum.inr (Subtype.ext he)
  · intro a
    obtain ⟨⟨x,b⟩,he⟩:=(snocWordEquiv n).surjective a.val
    change Fin.snoc x b=a.val at he
    have h:F (Fin.snoc x b):=he ▸ a.property
    cases b
    · exact ⟨Sum.inl ⟨x,h⟩,Subtype.ext he⟩
    · exact ⟨Sum.inr ⟨x,h⟩,Subtype.ext he⟩

theorem card_splitPred {n:ℕ}(F:Word (n+1)→Prop):
    Nat.card {a:Word (n+1) // F a}=
      Nat.card {x:Word n // F (Fin.snoc x false)}+
      Nat.card {x:Word n // F (Fin.snoc x true)}:=by
  rw [←Nat.card_congr (Equiv.ofBijective (splitPredMap F) (splitPredMap_bij F)),Nat.card_sum]

theorem card_filter_pred {n:ℕ}(F:Word n→Prop)[DecidablePred F]:
    Nat.card {a:Word n // F a}=(Finset.univ.filter F).card:=by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem card_or_and {n:ℕ}(P Q:Word n→Prop):
    Nat.card {a:Word n // P a∨Q a}+Nat.card {a:Word n // P a∧Q a}=
    Nat.card {a:Word n // P a}+Nat.card {a:Word n // Q a}:=by
  classical
  rw [card_filter_pred,card_filter_pred,card_filter_pred,card_filter_pred,
    Finset.filter_or,Finset.filter_and]
  exact Finset.card_union_add_card_inter _ _

theorem game_card_eq (n:ℕ)(F:Word n→Prop):
    Nat.card {a:Word n //GameWin n F a}=Nat.card {b:Word n //F b}:=by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [card_splitPred,card_splitPred]
    have h (b:Bool):(fun x:Word n=>GameWin (n+1) F (Fin.snoc x b))=
        GameWin n (lastFamily F b):=by funext x;exact propext (game_last n F x b)
    rw [h false,h true,ih,ih]
    change Nat.card {a:Word n // F (Fin.snoc a false)∨F (Fin.snoc a true)}+
      Nat.card {a:Word n // F (Fin.snoc a false)∧F (Fin.snoc a true)}=_
    exact card_or_and _ _

#print axioms game_card_eq
end
end SuperStandardIncidence
