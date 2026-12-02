module
public import CertificateData

@[expose] public section
namespace Wagner
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rowData1 : List SignTriple := [(0,3502,3354),(0,3354,3502)]

theorem left1 : leftMask 20 426 = 2 := by decide +kernel

theorem right1 : rowTriples 20 426 = rowData1 := by
  unfold rowTriples
  rw [validData_correct]
  decide +kernel

end Wagner
