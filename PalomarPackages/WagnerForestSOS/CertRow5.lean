module
public import CertificateData

@[expose] public section
namespace Wagner
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rowData5 : List SignTriple := [(0,3502,3266),(0,3266,3502)]

theorem left5 : leftMask 68 426 = 2 := by decide +kernel

theorem right5 : rowTriples 68 426 = rowData5 := by
  unfold rowTriples
  rw [validData_correct]
  decide +kernel

end Wagner
