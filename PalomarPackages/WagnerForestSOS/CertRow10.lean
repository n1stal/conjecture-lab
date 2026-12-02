module
public import CertificateData

@[expose] public section
namespace Wagner
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rowData10 : List SignTriple := [(0,3190,3861),(0,3861,3190)]

theorem left10 : leftMask 291 596 = -2 := by decide +kernel

theorem right10 : rowTriples 291 596 = rowData10 := by
  unfold rowTriples
  rw [validData_correct]
  decide +kernel

end Wagner
