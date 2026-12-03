module
public import OrdExAnchorHData
@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem ckh21_t:∀j:Fin 9,singleCheck (wsh (aidxh 21 j)):=by decide +kernel
theorem ckh21_m:∀j:Fin 9,∀i:Fin 207,TernaryRank.val (rowsh (aidxh 21 j)) i.val=(math (aidxh 21 j) i:ZMod 3):=by decide +kernel
theorem ckh21_i:∀j:Fin 9,TernaryRank.combine rowsh (invh (aidxh 21 j))=TernaryRank.unit (aidxh 21 j).val:=by decide +kernel
theorem ckh22_t:∀j:Fin 9,singleCheck (wsh (aidxh 22 j)):=by decide +kernel
theorem ckh22_m:∀j:Fin 9,∀i:Fin 207,TernaryRank.val (rowsh (aidxh 22 j)) i.val=(math (aidxh 22 j) i:ZMod 3):=by decide +kernel
theorem ckh22_i:∀j:Fin 9,TernaryRank.combine rowsh (invh (aidxh 22 j))=TernaryRank.unit (aidxh 22 j).val:=by decide +kernel
end OrdinaryExcess
