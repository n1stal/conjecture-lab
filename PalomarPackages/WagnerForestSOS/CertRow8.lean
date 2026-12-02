module
public import CertificateData

@[expose] public section
namespace Wagner
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rowData8 : List SignTriple := [(130,3502,3266),(130,3266,3502)]

theorem left8 : leftMask 198 296 = 2 := by decide +kernel

theorem right8 : rowTriples 198 296 = rowData8 := by
  unfold rowTriples
  rw [validData_correct]
  decide +kernel

end Wagner
