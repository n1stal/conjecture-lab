module
public import OrdExAnchorHData
@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem ckh09_t:∀j:Fin 9,singleCheck (wsh (aidxh 9 j)):=by decide +kernel
theorem ckh09_m:∀j:Fin 9,∀i:Fin 207,TernaryRank.val (rowsh (aidxh 9 j)) i.val=(math (aidxh 9 j) i:ZMod 3):=by decide +kernel
theorem ckh09_i:∀j:Fin 9,TernaryRank.combine rowsh (invh (aidxh 9 j))=TernaryRank.unit (aidxh 9 j).val:=by decide +kernel
theorem ckh10_t:∀j:Fin 9,singleCheck (wsh (aidxh 10 j)):=by decide +kernel
theorem ckh10_m:∀j:Fin 9,∀i:Fin 207,TernaryRank.val (rowsh (aidxh 10 j)) i.val=(math (aidxh 10 j) i:ZMod 3):=by decide +kernel
theorem ckh10_i:∀j:Fin 9,TernaryRank.combine rowsh (invh (aidxh 10 j))=TernaryRank.unit (aidxh 10 j).val:=by decide +kernel
theorem ckh11_t:∀j:Fin 9,singleCheck (wsh (aidxh 11 j)):=by decide +kernel
theorem ckh11_m:∀j:Fin 9,∀i:Fin 207,TernaryRank.val (rowsh (aidxh 11 j)) i.val=(math (aidxh 11 j) i:ZMod 3):=by decide +kernel
theorem ckh11_i:∀j:Fin 9,TernaryRank.combine rowsh (invh (aidxh 11 j))=TernaryRank.unit (aidxh 11 j).val:=by decide +kernel
end OrdinaryExcess
