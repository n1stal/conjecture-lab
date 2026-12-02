module
public import CertificateData

@[expose] public section
namespace Wagner
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rowData13 : List SignTriple := [(288,3502,4001),(288,4001,3502)]

theorem left13 : leftMask 807 136 = -2 := by decide +kernel

theorem right13 : rowTriples 807 136 = rowData13 := by
  unfold rowTriples
  rw [validData_correct]
  decide +kernel

end Wagner
