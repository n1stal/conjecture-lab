module
public import OrdExAnchorSData
@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem cks00_t:∀j:Fin 10,singleCheck (wss (aidxs 0 j)):=by decide +kernel
theorem cks00_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowss (aidxs 0 j)) i.val=(mats (aidxs 0 j) i:ZMod 3):=by decide +kernel
theorem cks00_i:∀j:Fin 10,TernaryRank.combine rowss (invs (aidxs 0 j))=TernaryRank.unit (aidxs 0 j).val:=by decide +kernel
theorem cks01_t:∀j:Fin 10,singleCheck (wss (aidxs 1 j)):=by decide +kernel
theorem cks01_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowss (aidxs 1 j)) i.val=(mats (aidxs 1 j) i:ZMod 3):=by decide +kernel
theorem cks01_i:∀j:Fin 10,TernaryRank.combine rowss (invs (aidxs 1 j))=TernaryRank.unit (aidxs 1 j).val:=by decide +kernel
theorem cks02_t:∀j:Fin 10,singleCheck (wss (aidxs 2 j)):=by decide +kernel
theorem cks02_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowss (aidxs 2 j)) i.val=(mats (aidxs 2 j) i:ZMod 3):=by decide +kernel
theorem cks02_i:∀j:Fin 10,TernaryRank.combine rowss (invs (aidxs 2 j))=TernaryRank.unit (aidxs 2 j).val:=by decide +kernel
end OrdinaryExcess
