module
public import OrdExAnchorAData
@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem cka03_t:∀j:Fin 10,singleCheck (wsa (aidxa 3 j)):=by decide +kernel
theorem cka03_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowsa (aidxa 3 j)) i.val=(mata (aidxa 3 j) i:ZMod 3):=by decide +kernel
theorem cka03_i:∀j:Fin 10,TernaryRank.combine rowsa (inva (aidxa 3 j))=TernaryRank.unit (aidxa 3 j).val:=by decide +kernel
theorem cka04_t:∀j:Fin 10,singleCheck (wsa (aidxa 4 j)):=by decide +kernel
theorem cka04_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowsa (aidxa 4 j)) i.val=(mata (aidxa 4 j) i:ZMod 3):=by decide +kernel
theorem cka04_i:∀j:Fin 10,TernaryRank.combine rowsa (inva (aidxa 4 j))=TernaryRank.unit (aidxa 4 j).val:=by decide +kernel
theorem cka05_t:∀j:Fin 10,singleCheck (wsa (aidxa 5 j)):=by decide +kernel
theorem cka05_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowsa (aidxa 5 j)) i.val=(mata (aidxa 5 j) i:ZMod 3):=by decide +kernel
theorem cka05_i:∀j:Fin 10,TernaryRank.combine rowsa (inva (aidxa 5 j))=TernaryRank.unit (aidxa 5 j).val:=by decide +kernel
end OrdinaryExcess
