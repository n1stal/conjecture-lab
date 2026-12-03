module
public import OrdExAnchorHData
@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem ckh12_t:∀j:Fin 9,singleCheck (wsh (aidxh 12 j)):=by decide +kernel
theorem ckh12_m:∀j:Fin 9,∀i:Fin 207,TernaryRank.val (rowsh (aidxh 12 j)) i.val=(math (aidxh 12 j) i:ZMod 3):=by decide +kernel
theorem ckh12_i:∀j:Fin 9,TernaryRank.combine rowsh (invh (aidxh 12 j))=TernaryRank.unit (aidxh 12 j).val:=by decide +kernel
theorem ckh13_t:∀j:Fin 9,singleCheck (wsh (aidxh 13 j)):=by decide +kernel
theorem ckh13_m:∀j:Fin 9,∀i:Fin 207,TernaryRank.val (rowsh (aidxh 13 j)) i.val=(math (aidxh 13 j) i:ZMod 3):=by decide +kernel
theorem ckh13_i:∀j:Fin 9,TernaryRank.combine rowsh (invh (aidxh 13 j))=TernaryRank.unit (aidxh 13 j).val:=by decide +kernel
theorem ckh14_t:∀j:Fin 9,singleCheck (wsh (aidxh 14 j)):=by decide +kernel
theorem ckh14_m:∀j:Fin 9,∀i:Fin 207,TernaryRank.val (rowsh (aidxh 14 j)) i.val=(math (aidxh 14 j) i:ZMod 3):=by decide +kernel
theorem ckh14_i:∀j:Fin 9,TernaryRank.combine rowsh (invh (aidxh 14 j))=TernaryRank.unit (aidxh 14 j).val:=by decide +kernel
end OrdinaryExcess
