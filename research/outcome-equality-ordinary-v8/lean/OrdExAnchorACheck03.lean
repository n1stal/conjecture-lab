module
public import OrdExAnchorAData
@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem cka09_t:∀j:Fin 10,singleCheck (wsa (aidxa 9 j)):=by decide +kernel
theorem cka09_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowsa (aidxa 9 j)) i.val=(mata (aidxa 9 j) i:ZMod 3):=by decide +kernel
theorem cka09_i:∀j:Fin 10,TernaryRank.combine rowsa (inva (aidxa 9 j))=TernaryRank.unit (aidxa 9 j).val:=by decide +kernel
theorem cka10_t:∀j:Fin 10,singleCheck (wsa (aidxa 10 j)):=by decide +kernel
theorem cka10_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowsa (aidxa 10 j)) i.val=(mata (aidxa 10 j) i:ZMod 3):=by decide +kernel
theorem cka10_i:∀j:Fin 10,TernaryRank.combine rowsa (inva (aidxa 10 j))=TernaryRank.unit (aidxa 10 j).val:=by decide +kernel
theorem cka11_t:∀j:Fin 10,singleCheck (wsa (aidxa 11 j)):=by decide +kernel
theorem cka11_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowsa (aidxa 11 j)) i.val=(mata (aidxa 11 j) i:ZMod 3):=by decide +kernel
theorem cka11_i:∀j:Fin 10,TernaryRank.combine rowsa (inva (aidxa 11 j))=TernaryRank.unit (aidxa 11 j).val:=by decide +kernel
end OrdinaryExcess
