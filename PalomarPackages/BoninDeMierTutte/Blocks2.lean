module
public import ChunkPred
@[expose] public section
namespace BoninTutte
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem block16 : ∀ C:↥hi5.powerset,blockCert (({4}:Finset E)∪C.val) := by decide
theorem block17 : ∀ C:↥hi5.powerset,blockCert (({0,4}:Finset E)∪C.val) := by decide
theorem block18 : ∀ C:↥hi5.powerset,blockCert (({1,4}:Finset E)∪C.val) := by decide
theorem block19 : ∀ C:↥hi5.powerset,blockCert (({0,1,4}:Finset E)∪C.val) := by decide
theorem block20 : ∀ C:↥hi5.powerset,blockCert (({2,4}:Finset E)∪C.val) := by decide
theorem block21 : ∀ C:↥hi5.powerset,blockCert (({0,2,4}:Finset E)∪C.val) := by decide
theorem block22 : ∀ C:↥hi5.powerset,blockCert (({1,2,4}:Finset E)∪C.val) := by decide
theorem block23 : ∀ C:↥hi5.powerset,blockCert (({0,1,2,4}:Finset E)∪C.val) := by decide
end BoninTutte
