module
public import OrdExAnchorHData
@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem ckh18_t:∀j:Fin 9,singleCheck (wsh (aidxh 18 j)):=by decide +kernel
theorem ckh18_m:∀j:Fin 9,∀i:Fin 207,TernaryRank.val (rowsh (aidxh 18 j)) i.val=(math (aidxh 18 j) i:ZMod 3):=by decide +kernel
theorem ckh18_i:∀j:Fin 9,TernaryRank.combine rowsh (invh (aidxh 18 j))=TernaryRank.unit (aidxh 18 j).val:=by decide +kernel
theorem ckh19_t:∀j:Fin 9,singleCheck (wsh (aidxh 19 j)):=by decide +kernel
theorem ckh19_m:∀j:Fin 9,∀i:Fin 207,TernaryRank.val (rowsh (aidxh 19 j)) i.val=(math (aidxh 19 j) i:ZMod 3):=by decide +kernel
theorem ckh19_i:∀j:Fin 9,TernaryRank.combine rowsh (invh (aidxh 19 j))=TernaryRank.unit (aidxh 19 j).val:=by decide +kernel
theorem ckh20_t:∀j:Fin 9,singleCheck (wsh (aidxh 20 j)):=by decide +kernel
theorem ckh20_m:∀j:Fin 9,∀i:Fin 207,TernaryRank.val (rowsh (aidxh 20 j)) i.val=(math (aidxh 20 j) i:ZMod 3):=by decide +kernel
theorem ckh20_i:∀j:Fin 9,TernaryRank.combine rowsh (invh (aidxh 20 j))=TernaryRank.unit (aidxh 20 j).val:=by decide +kernel
end OrdinaryExcess
