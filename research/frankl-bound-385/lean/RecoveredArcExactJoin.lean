import RecoveredArcSectors
open FranklMaxCert
namespace FranklRecovery.ArcBox
theorem exact_join_x (X Y A B:QBox)(i j:Scalar.Regime)
   (a:left X=A)(b:right X=B)(la:Region A Y i j)(lb:Region B Y i j):Region X Y i j :=
  split_x (X:=X) (Y:=Y) (i:=i) (j:=j) (a.symm ▸ la) (b.symm ▸ lb)
theorem exact_join_y (X Y A B:QBox)(i j:Scalar.Regime)
   (a:left Y=A)(b:right Y=B)(la:Region X A i j)(lb:Region X B i j):Region X Y i j :=
  split_y (X:=X) (Y:=Y) (i:=i) (j:=j) (a.symm ▸ la) (b.symm ▸ lb)
#print axioms exact_join_x
#print axioms exact_join_y
end FranklRecovery.ArcBox
