module
public import ChunkPred
@[expose] public section
namespace BoninTutte
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem block0 : ∀ C:↥hi5.powerset,blockCert ((∅:Finset E)∪C.val) := by decide
theorem block1 : ∀ C:↥hi5.powerset,blockCert (({0}:Finset E)∪C.val) := by decide
theorem block2 : ∀ C:↥hi5.powerset,blockCert (({1}:Finset E)∪C.val) := by decide
theorem block3 : ∀ C:↥hi5.powerset,blockCert (({0,1}:Finset E)∪C.val) := by decide
theorem block4 : ∀ C:↥hi5.powerset,blockCert (({2}:Finset E)∪C.val) := by decide
theorem block5 : ∀ C:↥hi5.powerset,blockCert (({0,2}:Finset E)∪C.val) := by decide
theorem block6 : ∀ C:↥hi5.powerset,blockCert (({1,2}:Finset E)∪C.val) := by decide
theorem block7 : ∀ C:↥hi5.powerset,blockCert (({0,1,2}:Finset E)∪C.val) := by decide
end BoninTutte
