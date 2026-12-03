module
public import OrdExAnchorSData
@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem cks09_t:∀j:Fin 10,singleCheck (wss (aidxs 9 j)):=by decide +kernel
theorem cks09_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowss (aidxs 9 j)) i.val=(mats (aidxs 9 j) i:ZMod 3):=by decide +kernel
theorem cks09_i:∀j:Fin 10,TernaryRank.combine rowss (invs (aidxs 9 j))=TernaryRank.unit (aidxs 9 j).val:=by decide +kernel
theorem cks10_t:∀j:Fin 10,singleCheck (wss (aidxs 10 j)):=by decide +kernel
theorem cks10_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowss (aidxs 10 j)) i.val=(mats (aidxs 10 j) i:ZMod 3):=by decide +kernel
theorem cks10_i:∀j:Fin 10,TernaryRank.combine rowss (invs (aidxs 10 j))=TernaryRank.unit (aidxs 10 j).val:=by decide +kernel
theorem cks11_t:∀j:Fin 10,singleCheck (wss (aidxs 11 j)):=by decide +kernel
theorem cks11_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowss (aidxs 11 j)) i.val=(mats (aidxs 11 j) i:ZMod 3):=by decide +kernel
theorem cks11_i:∀j:Fin 10,TernaryRank.combine rowss (invs (aidxs 11 j))=TernaryRank.unit (aidxs 11 j).val:=by decide +kernel
end OrdinaryExcess
