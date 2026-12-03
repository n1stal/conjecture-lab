module
public import OrdExAnchorAData
@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem cka00_t:∀j:Fin 10,singleCheck (wsa (aidxa 0 j)):=by decide +kernel
theorem cka00_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowsa (aidxa 0 j)) i.val=(mata (aidxa 0 j) i:ZMod 3):=by decide +kernel
theorem cka00_i:∀j:Fin 10,TernaryRank.combine rowsa (inva (aidxa 0 j))=TernaryRank.unit (aidxa 0 j).val:=by decide +kernel
theorem cka01_t:∀j:Fin 10,singleCheck (wsa (aidxa 1 j)):=by decide +kernel
theorem cka01_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowsa (aidxa 1 j)) i.val=(mata (aidxa 1 j) i:ZMod 3):=by decide +kernel
theorem cka01_i:∀j:Fin 10,TernaryRank.combine rowsa (inva (aidxa 1 j))=TernaryRank.unit (aidxa 1 j).val:=by decide +kernel
theorem cka02_t:∀j:Fin 10,singleCheck (wsa (aidxa 2 j)):=by decide +kernel
theorem cka02_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowsa (aidxa 2 j)) i.val=(mata (aidxa 2 j) i:ZMod 3):=by decide +kernel
theorem cka02_i:∀j:Fin 10,TernaryRank.combine rowsa (inva (aidxa 2 j))=TernaryRank.unit (aidxa 2 j).val:=by decide +kernel
end OrdinaryExcess
