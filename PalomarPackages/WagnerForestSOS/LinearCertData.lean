module
public import CertRow3
public import CertRow4
public import LinearCertRow2
public import CertRow7
public import CertRow8
public import CertRow9
public import CertRow11
public import LinearCertRow7
public import LinearCertRow8
public import CertRow12
public import CertRow13
public import CertRow14
public import CertRow15
public import CertRow16

@[expose] public section
namespace Wagner
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def posLinearTriples : List SignTriple := rowData4 ++ linearData7 ++ linearData7 ++ linearData7 ++ rowData13 ++ rowData16
def negLinearTriples : List SignTriple := rowData3 ++ linearData2 ++ linearData2 ++ linearData2 ++ rowData7 ++ rowData8 ++ rowData9 ++ rowData11 ++ linearData8 ++ linearData8 ++ rowData12 ++ rowData14 ++ rowData15
theorem linear_triplets_cancel : posLinearTriples.Perm negLinearTriples := by decide +kernel

end Wagner
