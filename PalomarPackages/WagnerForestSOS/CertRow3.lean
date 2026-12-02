module
public import CertificateData

@[expose] public section
namespace Wagner
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rowData3 : List SignTriple := [(18,3190,3354),(18,3354,3190)]

theorem left3 : leftMask 30 352 = 2 := by decide +kernel

theorem right3 : rowTriples 30 352 = rowData3 := by
  unfold rowTriples
  rw [validData_correct]
  decide +kernel

end Wagner
