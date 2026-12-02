module
public import ChunkPred
@[expose] public section
namespace BoninTutte
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem block8 : ∀ C:↥hi5.powerset,blockCert (({3}:Finset E)∪C.val) := by decide
theorem block9 : ∀ C:↥hi5.powerset,blockCert (({0,3}:Finset E)∪C.val) := by decide
theorem block10 : ∀ C:↥hi5.powerset,blockCert (({1,3}:Finset E)∪C.val) := by decide
theorem block11 : ∀ C:↥hi5.powerset,blockCert (({0,1,3}:Finset E)∪C.val) := by decide
theorem block12 : ∀ C:↥hi5.powerset,blockCert (({2,3}:Finset E)∪C.val) := by decide
theorem block13 : ∀ C:↥hi5.powerset,blockCert (({0,2,3}:Finset E)∪C.val) := by decide
theorem block14 : ∀ C:↥hi5.powerset,blockCert (({1,2,3}:Finset E)∪C.val) := by decide
theorem block15 : ∀ C:↥hi5.powerset,blockCert (({0,1,2,3}:Finset E)∪C.val) := by decide
end BoninTutte
