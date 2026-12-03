module
public import OrdExAnchorSData
@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem cks12_t:∀j:Fin 10,singleCheck (wss (aidxs 12 j)):=by decide +kernel
theorem cks12_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowss (aidxs 12 j)) i.val=(mats (aidxs 12 j) i:ZMod 3):=by decide +kernel
theorem cks12_i:∀j:Fin 10,TernaryRank.combine rowss (invs (aidxs 12 j))=TernaryRank.unit (aidxs 12 j).val:=by decide +kernel
theorem cks13_t:∀j:Fin 10,singleCheck (wss (aidxs 13 j)):=by decide +kernel
theorem cks13_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowss (aidxs 13 j)) i.val=(mats (aidxs 13 j) i:ZMod 3):=by decide +kernel
theorem cks13_i:∀j:Fin 10,TernaryRank.combine rowss (invs (aidxs 13 j))=TernaryRank.unit (aidxs 13 j).val:=by decide +kernel
theorem cks14_t:∀j:Fin 10,singleCheck (wss (aidxs 14 j)):=by decide +kernel
theorem cks14_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowss (aidxs 14 j)) i.val=(mats (aidxs 14 j) i:ZMod 3):=by decide +kernel
theorem cks14_i:∀j:Fin 10,TernaryRank.combine rowss (invs (aidxs 14 j))=TernaryRank.unit (aidxs 14 j).val:=by decide +kernel
end OrdinaryExcess
