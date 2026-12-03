module
public import OrdExAnchorSData
@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem cks15_t:∀j:Fin 10,singleCheck (wss (aidxs 15 j)):=by decide +kernel
theorem cks15_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowss (aidxs 15 j)) i.val=(mats (aidxs 15 j) i:ZMod 3):=by decide +kernel
theorem cks15_i:∀j:Fin 10,TernaryRank.combine rowss (invs (aidxs 15 j))=TernaryRank.unit (aidxs 15 j).val:=by decide +kernel
theorem cks16_t:∀j:Fin 10,singleCheck (wss (aidxs 16 j)):=by decide +kernel
theorem cks16_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowss (aidxs 16 j)) i.val=(mats (aidxs 16 j) i:ZMod 3):=by decide +kernel
theorem cks16_i:∀j:Fin 10,TernaryRank.combine rowss (invs (aidxs 16 j))=TernaryRank.unit (aidxs 16 j).val:=by decide +kernel
theorem cks17_t:∀j:Fin 10,singleCheck (wss (aidxs 17 j)):=by decide +kernel
theorem cks17_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowss (aidxs 17 j)) i.val=(mats (aidxs 17 j) i:ZMod 3):=by decide +kernel
theorem cks17_i:∀j:Fin 10,TernaryRank.combine rowss (invs (aidxs 17 j))=TernaryRank.unit (aidxs 17 j).val:=by decide +kernel
end OrdinaryExcess
