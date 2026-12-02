module
public import Chunk
@[expose] public section
namespace BoninTutte
open Finset Matroid

def certSimpleFlat (rr:Finset E→ℕ) (B:Finset E) : Prop :=
  B.card=3 ∧ rr B=2 ∧ (∀e∈B,rr (B.erase e)=2) ∧ ∀e:E,e∉B → rr (insert e B)>2
instance(rr:Finset E→ℕ)(B:Finset E) : Decidable (certSimpleFlat rr B) := by unfold certSimpleFlat;infer_instance

def blockCert (B:Finset E) : Prop :=
  (pathBase P0 Q0 B → ∀ z:↥cuts0,(B∩z.val.1).card≤z.val.2) ∧
  (pathBase P1 Q1 B → ∀ z:↥cuts1,(B∩z.val.1).card≤z.val.2) ∧
  (pathBase P0 Q0 (witness0 B) ∧ (B∩witness0 B).card=fastRank0 B) ∧
  (pathBase P1 Q1 (witness1 B) ∧ (B∩witness1 B).card=fastRank1 B) ∧
  ((switch B).card=B.card ∧ fastRank1 (switch B)=fastRank0 B ∧ switchBack (switch B)=B) ∧
  switch (switchBack B)=B ∧ ¬certSimpleFlat fastRank0 B

instance (B:Finset E) : Decidable (blockCert B) := by unfold blockCert;infer_instance
end BoninTutte
