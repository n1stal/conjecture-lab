module
public import CertificateData
@[expose] public section
namespace Wagner
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def linearData2 : List SignTriple := [(2,3354,3266),(2,3266,3354)]
theorem linearLeft2 : leftMask 74 400 = 2 := by decide +kernel
theorem linearRight2 : rowTriples 74 400 = linearData2 := by
  unfold rowTriples
  rw [validData_correct]
  decide +kernel
end Wagner
