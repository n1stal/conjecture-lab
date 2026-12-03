module
public import OrdExAnchorHData
@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem ckh15_t:∀j:Fin 9,singleCheck (wsh (aidxh 15 j)):=by decide +kernel
theorem ckh15_m:∀j:Fin 9,∀i:Fin 207,TernaryRank.val (rowsh (aidxh 15 j)) i.val=(math (aidxh 15 j) i:ZMod 3):=by decide +kernel
theorem ckh15_i:∀j:Fin 9,TernaryRank.combine rowsh (invh (aidxh 15 j))=TernaryRank.unit (aidxh 15 j).val:=by decide +kernel
theorem ckh16_t:∀j:Fin 9,singleCheck (wsh (aidxh 16 j)):=by decide +kernel
theorem ckh16_m:∀j:Fin 9,∀i:Fin 207,TernaryRank.val (rowsh (aidxh 16 j)) i.val=(math (aidxh 16 j) i:ZMod 3):=by decide +kernel
theorem ckh16_i:∀j:Fin 9,TernaryRank.combine rowsh (invh (aidxh 16 j))=TernaryRank.unit (aidxh 16 j).val:=by decide +kernel
theorem ckh17_t:∀j:Fin 9,singleCheck (wsh (aidxh 17 j)):=by decide +kernel
theorem ckh17_m:∀j:Fin 9,∀i:Fin 207,TernaryRank.val (rowsh (aidxh 17 j)) i.val=(math (aidxh 17 j) i:ZMod 3):=by decide +kernel
theorem ckh17_i:∀j:Fin 9,TernaryRank.combine rowsh (invh (aidxh 17 j))=TernaryRank.unit (aidxh 17 j).val:=by decide +kernel
end OrdinaryExcess
