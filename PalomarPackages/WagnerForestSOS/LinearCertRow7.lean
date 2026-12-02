module
public import CertificateData
@[expose] public section
namespace Wagner
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def linearData7 : List SignTriple := [(0,3266,3861),(0,3861,3266)]
theorem linearLeft7 : leftMask 323 660 = -2 := by decide +kernel
theorem linearRight7 : rowTriples 323 660 = linearData7 := by
  unfold rowTriples
  rw [validData_correct]
  decide +kernel
end Wagner
