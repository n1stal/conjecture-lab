module
public import OrdExAnchorAData
@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem cka15_t:∀j:Fin 10,singleCheck (wsa (aidxa 15 j)):=by decide +kernel
theorem cka15_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowsa (aidxa 15 j)) i.val=(mata (aidxa 15 j) i:ZMod 3):=by decide +kernel
theorem cka15_i:∀j:Fin 10,TernaryRank.combine rowsa (inva (aidxa 15 j))=TernaryRank.unit (aidxa 15 j).val:=by decide +kernel
theorem cka16_t:∀j:Fin 10,singleCheck (wsa (aidxa 16 j)):=by decide +kernel
theorem cka16_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowsa (aidxa 16 j)) i.val=(mata (aidxa 16 j) i:ZMod 3):=by decide +kernel
theorem cka16_i:∀j:Fin 10,TernaryRank.combine rowsa (inva (aidxa 16 j))=TernaryRank.unit (aidxa 16 j).val:=by decide +kernel
theorem cka17_t:∀j:Fin 10,singleCheck (wsa (aidxa 17 j)):=by decide +kernel
theorem cka17_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowsa (aidxa 17 j)) i.val=(mata (aidxa 17 j) i:ZMod 3):=by decide +kernel
theorem cka17_i:∀j:Fin 10,TernaryRank.combine rowsa (inva (aidxa 17 j))=TernaryRank.unit (aidxa 17 j).val:=by decide +kernel
end OrdinaryExcess
