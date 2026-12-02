module
public import CertificateData

@[expose] public section
namespace Wagner
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rowData2 : List SignTriple := [(2,3502,3354),(2,3354,3502)]

theorem left2 : leftMask 22 424 = 2 := by decide +kernel

theorem right2 : rowTriples 22 424 = rowData2 := by
  unfold rowTriples
  rw [validData_correct]
  decide +kernel

end Wagner
