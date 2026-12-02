module
public import CertificateData

@[expose] public section
namespace Wagner
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rowData11 : List SignTriple := [(20,3190,3861),(20,3861,3190)]

theorem left11 : leftMask 311 576 = -2 := by decide +kernel

theorem right11 : rowTriples 311 576 = rowData11 := by
  unfold rowTriples
  rw [validData_correct]
  decide +kernel

end Wagner
