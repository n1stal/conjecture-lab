module
public import OrdExAnchorAData
@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem cka12_t:∀j:Fin 10,singleCheck (wsa (aidxa 12 j)):=by decide +kernel
theorem cka12_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowsa (aidxa 12 j)) i.val=(mata (aidxa 12 j) i:ZMod 3):=by decide +kernel
theorem cka12_i:∀j:Fin 10,TernaryRank.combine rowsa (inva (aidxa 12 j))=TernaryRank.unit (aidxa 12 j).val:=by decide +kernel
theorem cka13_t:∀j:Fin 10,singleCheck (wsa (aidxa 13 j)):=by decide +kernel
theorem cka13_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowsa (aidxa 13 j)) i.val=(mata (aidxa 13 j) i:ZMod 3):=by decide +kernel
theorem cka13_i:∀j:Fin 10,TernaryRank.combine rowsa (inva (aidxa 13 j))=TernaryRank.unit (aidxa 13 j).val:=by decide +kernel
theorem cka14_t:∀j:Fin 10,singleCheck (wsa (aidxa 14 j)):=by decide +kernel
theorem cka14_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowsa (aidxa 14 j)) i.val=(mata (aidxa 14 j) i:ZMod 3):=by decide +kernel
theorem cka14_i:∀j:Fin 10,TernaryRank.combine rowsa (inva (aidxa 14 j))=TernaryRank.unit (aidxa 14 j).val:=by decide +kernel
end OrdinaryExcess
