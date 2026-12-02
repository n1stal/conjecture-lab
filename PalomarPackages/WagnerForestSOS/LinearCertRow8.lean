module
public import CertificateData
@[expose] public section
namespace Wagner
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def linearData8 : List SignTriple := [(32,3190,4001),(0,3266,3861),(128,3266,4001),(128,3266,4001),(0,3266,3861),(0,3861,3266),(0,3861,3266),(32,4001,3190),(128,4001,3266),(128,4001,3266)]
theorem linearLeft8 : leftMask 511 512 = -6 := by decide +kernel
theorem linearRight8 : rowTriples 511 512 = linearData8 := by
  unfold rowTriples
  rw [validData_correct]
  decide +kernel
end Wagner
