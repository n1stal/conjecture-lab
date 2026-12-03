module
public import OrdExAnchorSData
@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem cks06_t:∀j:Fin 10,singleCheck (wss (aidxs 6 j)):=by decide +kernel
theorem cks06_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowss (aidxs 6 j)) i.val=(mats (aidxs 6 j) i:ZMod 3):=by decide +kernel
theorem cks06_i:∀j:Fin 10,TernaryRank.combine rowss (invs (aidxs 6 j))=TernaryRank.unit (aidxs 6 j).val:=by decide +kernel
theorem cks07_t:∀j:Fin 10,singleCheck (wss (aidxs 7 j)):=by decide +kernel
theorem cks07_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowss (aidxs 7 j)) i.val=(mats (aidxs 7 j) i:ZMod 3):=by decide +kernel
theorem cks07_i:∀j:Fin 10,TernaryRank.combine rowss (invs (aidxs 7 j))=TernaryRank.unit (aidxs 7 j).val:=by decide +kernel
theorem cks08_t:∀j:Fin 10,singleCheck (wss (aidxs 8 j)):=by decide +kernel
theorem cks08_m:∀j:Fin 10,∀i:Fin 180,TernaryRank.val (rowss (aidxs 8 j)) i.val=(mats (aidxs 8 j) i:ZMod 3):=by decide +kernel
theorem cks08_i:∀j:Fin 10,TernaryRank.combine rowss (invs (aidxs 8 j))=TernaryRank.unit (aidxs 8 j).val:=by decide +kernel
end OrdinaryExcess
