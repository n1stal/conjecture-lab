module
public import CertificateData

@[expose] public section
namespace Wagner
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rowData12 : List SignTriple := [(272,3354,3861),(272,3861,3354)]

theorem left12 : leftMask 795 4 = -2 := by decide +kernel

theorem right12 : rowTriples 795 4 = rowData12 := by
  unfold rowTriples
  rw [validData_correct]
  decide +kernel

end Wagner
