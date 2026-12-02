module
public import CertificateData

@[expose] public section
namespace Wagner
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rowData6 : List SignTriple := [(2,3502,3266),(2,3266,3502)]

theorem left6 : leftMask 70 424 = 2 := by decide +kernel

theorem right6 : rowTriples 70 424 = rowData6 := by
  unfold rowTriples
  rw [validData_correct]
  decide +kernel

end Wagner
