module
public import CertificateData

@[expose] public section
namespace Wagner
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rowData4 : List SignTriple := [(64,3789,3266),(64,3266,3789)]

theorem left4 : leftMask 67 652 = 2 := by decide +kernel

theorem right4 : rowTriples 67 652 = rowData4 := by
  unfold rowTriples
  rw [validData_correct]
  decide +kernel

end Wagner
