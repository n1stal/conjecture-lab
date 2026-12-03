module
public import OrdExAnchorHData
@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem ckh03_t:∀j:Fin 9,singleCheck (wsh (aidxh 3 j)):=by decide +kernel
theorem ckh03_m:∀j:Fin 9,∀i:Fin 207,TernaryRank.val (rowsh (aidxh 3 j)) i.val=(math (aidxh 3 j) i:ZMod 3):=by decide +kernel
theorem ckh03_i:∀j:Fin 9,TernaryRank.combine rowsh (invh (aidxh 3 j))=TernaryRank.unit (aidxh 3 j).val:=by decide +kernel
theorem ckh04_t:∀j:Fin 9,singleCheck (wsh (aidxh 4 j)):=by decide +kernel
theorem ckh04_m:∀j:Fin 9,∀i:Fin 207,TernaryRank.val (rowsh (aidxh 4 j)) i.val=(math (aidxh 4 j) i:ZMod 3):=by decide +kernel
theorem ckh04_i:∀j:Fin 9,TernaryRank.combine rowsh (invh (aidxh 4 j))=TernaryRank.unit (aidxh 4 j).val:=by decide +kernel
theorem ckh05_t:∀j:Fin 9,singleCheck (wsh (aidxh 5 j)):=by decide +kernel
theorem ckh05_m:∀j:Fin 9,∀i:Fin 207,TernaryRank.val (rowsh (aidxh 5 j)) i.val=(math (aidxh 5 j) i:ZMod 3):=by decide +kernel
theorem ckh05_i:∀j:Fin 9,TernaryRank.combine rowsh (invh (aidxh 5 j))=TernaryRank.unit (aidxh 5 j).val:=by decide +kernel
end OrdinaryExcess
