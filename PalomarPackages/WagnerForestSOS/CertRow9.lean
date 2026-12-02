module
public import CertificateData

@[expose] public section
namespace Wagner
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rowData9 : List SignTriple := [(66,3190,3266),(68,3190,3789),(66,3266,3190),(68,3789,3190),(192,3789,3266),(192,3266,3789)]

theorem left9 : leftMask 255 512 = 6 := by decide +kernel

theorem right9 : rowTriples 255 512 = rowData9 := by
  unfold rowTriples
  rw [validData_correct]
  decide +kernel

end Wagner
