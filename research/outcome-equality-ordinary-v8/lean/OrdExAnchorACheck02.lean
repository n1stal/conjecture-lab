module
public import OrdExAnchorAData
@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem cka06_t:∀j:Fin 10,singleCheck (wsa (aidxa 6 j)):=by decide +kernel
theorem cka06_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowsa (aidxa 6 j)) i.val=(mata (aidxa 6 j) i:ZMod 3):=by decide +kernel
theorem cka06_i:∀j:Fin 10,TernaryRank.combine rowsa (inva (aidxa 6 j))=TernaryRank.unit (aidxa 6 j).val:=by decide +kernel
theorem cka07_t:∀j:Fin 10,singleCheck (wsa (aidxa 7 j)):=by decide +kernel
theorem cka07_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowsa (aidxa 7 j)) i.val=(mata (aidxa 7 j) i:ZMod 3):=by decide +kernel
theorem cka07_i:∀j:Fin 10,TernaryRank.combine rowsa (inva (aidxa 7 j))=TernaryRank.unit (aidxa 7 j).val:=by decide +kernel
theorem cka08_t:∀j:Fin 10,singleCheck (wsa (aidxa 8 j)):=by decide +kernel
theorem cka08_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowsa (aidxa 8 j)) i.val=(mata (aidxa 8 j) i:ZMod 3):=by decide +kernel
theorem cka08_i:∀j:Fin 10,TernaryRank.combine rowsa (inva (aidxa 8 j))=TernaryRank.unit (aidxa 8 j).val:=by decide +kernel
end OrdinaryExcess
