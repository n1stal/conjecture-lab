module
public import Arrangement
@[expose] public section
namespace LWWField
open Finset Submodule
open scoped BigOperators
noncomputable section
open Classical
set_option linter.unusedSectionVars false
variable {E F W:Type*} [hE:Fintype E] [hDec:DecidableEq E] [hFField:Field F] [hF:Fintype F]
variable [hAdd:AddCommGroup W] [hModule:Module F W] [hFin:Module.Finite F W]

/-- Length of the terminal run satisfying the condition, including length zero. -/
def terminalRunLength (P:E→X→Prop){k:ℕ}(x:Fin k→X)(e:E) : ℕ :=
  ((range (k+1)).filter (fun l=>∀ i : Fin k, k ≤ i.val+l → P e (x i))).card-1

theorem terminalRunLength_eq (P:E→X→Prop){k:ℕ}(x:Fin k→X)(e:E) :
    terminalRunLength P x e=suffixLength P x e := by
  have he : (range (k+1)).filter (suffixOK P x e)=range (suffixLength P x e+1) := by
    ext l
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨hl,hs⟩
      exact Nat.lt_succ_of_le ((suffixOK_iff_le P x e l (Nat.le_of_lt_succ hl)).mp hs)
    · intro hl
      have hl' := Nat.le_of_lt_succ hl
      exact ⟨Nat.lt_succ_of_le (hl'.trans (suffixLength_le P x e)),
        (suffixOK_iff_le P x e l (hl'.trans (suffixLength_le P x e))).mpr hl'⟩
  have hf : (range (k+1)).filter (fun l=>∀ i : Fin k, k ≤ i.val+l → P e (x i)) =
      (range (k+1)).filter (suffixOK P x e) := by
    ext l
    simp [suffixOK]
  rw [terminalRunLength,hf,he,card_range]
  omega

/-- Count actual ordered tuples of points in the dual of the representation span:
for each represented hyperplane, the final run of tuple entries in it has even length. -/
def terminalParityCount (v:E→W)(k:ℕ) : ℕ :=
  Nat.card {x:Fin k→ArrangementSpace (F:=F) v //
    ∀e:E,Even (terminalRunLength (hyperplaneMembership (F:=F) v) x e)}

theorem terminalParityCount_eq (v:E→W)(k:ℕ) :
    terminalParityCount (F:=F) v k=representedTupleCount (F:=F) v k := by
  let := arrangementFintype (F:=F) v
  let T := (univ:Finset (Fin k→ArrangementSpace (F:=F) v)).filter
    (goodTuple (hyperplaneMembership (F:=F) v))
  have hmem (x:Fin k→ArrangementSpace (F:=F) v) :
      (∀e:E,Even (terminalRunLength (hyperplaneMembership (F:=F) v) x e)) ↔ x∈T := by
    simp only [terminalRunLength_eq,T,mem_filter,mem_univ,true_and,goodTuple]
  have hc := Nat.card_congr (Equiv.subtypeEquivRight hmem)
  calc
    _ = Nat.card T := hc
    _ = T.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    _ = _ := rfl

/-- Exact source Problem 4.3, all finite fields and all chain lengths. -/
theorem lazzaro_wakefield_weiss_problem_4_3
    (M:Matroid E)(v:E→W)(h:Represents (F:=F) M v)(k:ℕ) :
    matroidChainEvaluation M (Fintype.card F) k=(terminalParityCount (F:=F) v k:ℤ) := by
  rw [terminalParityCount_eq]
  exact finite_field_interpretation M v h k

#print axioms lazzaro_wakefield_weiss_problem_4_3
end
end LWWField
