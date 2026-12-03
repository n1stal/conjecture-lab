module
public import OrdExAnchorHData
@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem ckh00_t:∀j:Fin 9,singleCheck (wsh (aidxh 0 j)):=by decide +kernel
theorem ckh00_m:∀j:Fin 9,∀i:Fin 207,TernaryRank.val (rowsh (aidxh 0 j)) i.val=(math (aidxh 0 j) i:ZMod 3):=by decide +kernel
theorem ckh00_i:∀j:Fin 9,TernaryRank.combine rowsh (invh (aidxh 0 j))=TernaryRank.unit (aidxh 0 j).val:=by decide +kernel
theorem ckh01_t:∀j:Fin 9,singleCheck (wsh (aidxh 1 j)):=by decide +kernel
theorem ckh01_m:∀j:Fin 9,∀i:Fin 207,TernaryRank.val (rowsh (aidxh 1 j)) i.val=(math (aidxh 1 j) i:ZMod 3):=by decide +kernel
theorem ckh01_i:∀j:Fin 9,TernaryRank.combine rowsh (invh (aidxh 1 j))=TernaryRank.unit (aidxh 1 j).val:=by decide +kernel
theorem ckh02_t:∀j:Fin 9,singleCheck (wsh (aidxh 2 j)):=by decide +kernel
theorem ckh02_m:∀j:Fin 9,∀i:Fin 207,TernaryRank.val (rowsh (aidxh 2 j)) i.val=(math (aidxh 2 j) i:ZMod 3):=by decide +kernel
theorem ckh02_i:∀j:Fin 9,TernaryRank.combine rowsh (invh (aidxh 2 j))=TernaryRank.unit (aidxh 2 j).val:=by decide +kernel
end OrdinaryExcess
