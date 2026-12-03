module
public import OrdExAnchorSData
@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem cks03_t:∀j:Fin 10,singleCheck (wss (aidxs 3 j)):=by decide +kernel
theorem cks03_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowss (aidxs 3 j)) i.val=(mats (aidxs 3 j) i:ZMod 3):=by decide +kernel
theorem cks03_i:∀j:Fin 10,TernaryRank.combine rowss (invs (aidxs 3 j))=TernaryRank.unit (aidxs 3 j).val:=by decide +kernel
theorem cks04_t:∀j:Fin 10,singleCheck (wss (aidxs 4 j)):=by decide +kernel
theorem cks04_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowss (aidxs 4 j)) i.val=(mats (aidxs 4 j) i:ZMod 3):=by decide +kernel
theorem cks04_i:∀j:Fin 10,TernaryRank.combine rowss (invs (aidxs 4 j))=TernaryRank.unit (aidxs 4 j).val:=by decide +kernel
theorem cks05_t:∀j:Fin 10,singleCheck (wss (aidxs 5 j)):=by decide +kernel
theorem cks05_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowss (aidxs 5 j)) i.val=(mats (aidxs 5 j) i:ZMod 3):=by decide +kernel
theorem cks05_i:∀j:Fin 10,TernaryRank.combine rowss (invs (aidxs 5 j))=TernaryRank.unit (aidxs 5 j).val:=by decide +kernel
end OrdinaryExcess
