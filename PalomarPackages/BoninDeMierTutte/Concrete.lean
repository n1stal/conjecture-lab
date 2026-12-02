module
public import PathExchange
public import FamilyMatroid
@[expose] public section
namespace BoninTutte
open Matroid
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def P0 : Finset E := {2,6,7,9}
def Q0 : Finset E := {0,1,4,5}
def P1 : Finset E := {2,5,7,9}
def Q1 : Finset E := {0,1,3,6}

instance {n:ℕ} (P Q B:Finset (Fin n)) : Decidable (pathBase P Q B) := by
  unfold pathBase;infer_instance
instance {n:ℕ} (Q:Finset (Fin n)) (i:Fin n) : Decidable (cornerEN Q i) := by
  unfold cornerEN;infer_instance
instance {n:ℕ} (P:Finset (Fin n)) (i:Fin n) : Decidable (cornerNE P i) := by
  unfold cornerNE;infer_instance
instance {n:ℕ} (P Q:Finset (Fin n)) : Decidable (noMixed P Q) := by
  unfold noMixed;infer_instance
instance {n:ℕ} (P Q:Finset (Fin n)) : Decidable (connectedPaths P Q) := by
  unfold connectedPaths;infer_instance

def baseFamily (P Q:Finset E) : Finset (Finset E) := (Finset.univ.powersetCard 4).filter (pathBase P Q)

theorem p0_card : P0.card=4 := by decide
theorem p1_card : P1.card=4 := by decide
theorem p0_nomixed : noMixed P0 Q0 := by decide
theorem p0_connected : connectedPaths P0 Q0 := by decide
theorem p1_connected : connectedPaths P1 Q1 := by decide

theorem mem_baseFamily (P Q:Finset E) (hP:P.card=4) (B:Finset E) :
    B∈baseFamily P Q ↔ pathBase P Q B := by
  simp only [baseFamily,Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_univ,true_and]
  unfold pathBase
  rw [hP]
  tauto

theorem p0_nonempty : (baseFamily P0 Q0).Nonempty := ⟨P0,(by decide)⟩
theorem p1_nonempty : (baseFamily P1 Q1).Nonempty := ⟨P1,(by decide)⟩

def checkExchange (F:Finset (Finset E)) : Prop :=
  ∀ A∈F,∀ B∈F,∀ x∈A, x∉B → ∃ y∈B,y∉A ∧ insert y (A.erase x)∈F

theorem exchange_baseFamily (P Q:Finset E)(hP:P.card=4) : ExchangeF (baseFamily P Q) := by
  intro A hA B hB x hxA hxB
  obtain ⟨y,hyB,hyA,hNew⟩:=path_exchange P Q A B ((mem_baseFamily P Q hP A).mp hA) ((mem_baseFamily P Q hP B).mp hB) x hxA hxB
  exact ⟨y,hyB,hyA,(mem_baseFamily P Q hP _).mpr hNew⟩
theorem exchange0 : ExchangeF (baseFamily P0 Q0) := exchange_baseFamily P0 Q0 p0_card
theorem exchange1 : ExchangeF (baseFamily P1 Q1) := exchange_baseFamily P1 Q1 p1_card

#print axioms exchange0
#print axioms exchange1
end BoninTutte
