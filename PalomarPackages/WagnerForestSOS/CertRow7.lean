module
public import CertificateData

@[expose] public section
namespace Wagner
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rowData7 : List SignTriple := [(66,3190,3266),(66,3266,3190)]

theorem left7 : leftMask 198 48 = 2 := by decide +kernel

theorem right7 : rowTriples 198 48 = rowData7 := by
  unfold rowTriples
  rw [validData_correct]
  decide +kernel

end Wagner
