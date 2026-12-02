module
public import ChunkPred
@[expose] public section
namespace BoninTutte
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem block24 : ∀ C:↥hi5.powerset,blockCert (({3,4}:Finset E)∪C.val) := by decide
theorem block25 : ∀ C:↥hi5.powerset,blockCert (({0,3,4}:Finset E)∪C.val) := by decide
theorem block26 : ∀ C:↥hi5.powerset,blockCert (({1,3,4}:Finset E)∪C.val) := by decide
theorem block27 : ∀ C:↥hi5.powerset,blockCert (({0,1,3,4}:Finset E)∪C.val) := by decide
theorem block28 : ∀ C:↥hi5.powerset,blockCert (({2,3,4}:Finset E)∪C.val) := by decide
theorem block29 : ∀ C:↥hi5.powerset,blockCert (({0,2,3,4}:Finset E)∪C.val) := by decide
theorem block30 : ∀ C:↥hi5.powerset,blockCert (({1,2,3,4}:Finset E)∪C.val) := by decide
theorem block31 : ∀ C:↥hi5.powerset,blockCert (({0,1,2,3,4}:Finset E)∪C.val) := by decide
end BoninTutte
