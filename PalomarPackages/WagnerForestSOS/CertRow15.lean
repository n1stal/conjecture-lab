module
public import CertificateData

@[expose] public section
namespace Wagner
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rowData15 : List SignTriple := [(0,3266,3861),(2,3354,3266),(8,3354,3789),(64,3266,3789),(2,3266,3354),(8,3789,3354),(64,3789,3266),(0,3861,3266)]

theorem left15 : leftMask 859 132 = 0 := by decide +kernel

theorem right15 : rowTriples 859 132 = rowData15 := by
  unfold rowTriples
  rw [validData_correct]
  decide +kernel

end Wagner
