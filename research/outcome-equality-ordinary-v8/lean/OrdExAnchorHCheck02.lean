module
public import OrdExAnchorHData
@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem ckh06_t:∀j:Fin 9,singleCheck (wsh (aidxh 6 j)):=by decide +kernel
theorem ckh06_m:∀j:Fin 9,∀i:Fin 207,TernaryRank.val (rowsh (aidxh 6 j)) i.val=(math (aidxh 6 j) i:ZMod 3):=by decide +kernel
theorem ckh06_i:∀j:Fin 9,TernaryRank.combine rowsh (invh (aidxh 6 j))=TernaryRank.unit (aidxh 6 j).val:=by decide +kernel
theorem ckh07_t:∀j:Fin 9,singleCheck (wsh (aidxh 7 j)):=by decide +kernel
theorem ckh07_m:∀j:Fin 9,∀i:Fin 207,TernaryRank.val (rowsh (aidxh 7 j)) i.val=(math (aidxh 7 j) i:ZMod 3):=by decide +kernel
theorem ckh07_i:∀j:Fin 9,TernaryRank.combine rowsh (invh (aidxh 7 j))=TernaryRank.unit (aidxh 7 j).val:=by decide +kernel
theorem ckh08_t:∀j:Fin 9,singleCheck (wsh (aidxh 8 j)):=by decide +kernel
theorem ckh08_m:∀j:Fin 9,∀i:Fin 207,TernaryRank.val (rowsh (aidxh 8 j)) i.val=(math (aidxh 8 j) i:ZMod 3):=by decide +kernel
theorem ckh08_i:∀j:Fin 9,TernaryRank.combine rowsh (invh (aidxh 8 j))=TernaryRank.unit (aidxh 8 j).val:=by decide +kernel
end OrdinaryExcess
