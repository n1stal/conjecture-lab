module
public import CertificateData

@[expose] public section
namespace Wagner
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rowData14 : List SignTriple := [(256,3354,4001),(256,3354,4001),(260,3502,3861),(288,3502,4001),(272,3354,3861),(260,3861,3502),(272,3861,3354),(256,4001,3354),(256,4001,3354),(288,4001,3502)]

theorem left14 : leftMask 831 128 = -6 := by decide +kernel

theorem right14 : rowTriples 831 128 = rowData14 := by
  unfold rowTriples
  rw [validData_correct]
  decide +kernel

end Wagner
