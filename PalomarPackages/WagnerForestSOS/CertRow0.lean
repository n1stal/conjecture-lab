module
public import CertificateData

@[expose] public section
namespace Wagner
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rowData0 : List SignTriple := [(0,3190,3354),(0,3354,3190)]

theorem left0 : leftMask 12 370 = 2 := by decide +kernel

theorem right0 : rowTriples 12 370 = rowData0 := by
  unfold rowTriples
  rw [validData_correct]
  decide +kernel

end Wagner
