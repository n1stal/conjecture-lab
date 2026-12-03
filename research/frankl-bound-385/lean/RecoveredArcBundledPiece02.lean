import RecoveredArcExactJoin
import RecoveredArcGroup022
import RecoveredArcGroup023
import RecoveredArcGroup024
import RecoveredArcGroup025
import RecoveredArcGroup026
import RecoveredArcGroup027
import RecoveredArcGroup028
import RecoveredArcGroup029
import RecoveredArcGroup030
import RecoveredArcGroup031
import RecoveredArcGroup032
import RecoveredArcGroup033
import RecoveredArcGroup034
import RecoveredArcGroup035
import RecoveredArcGroup036
import RecoveredArcGroup037
import RecoveredArcGroup038
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxHeartbeats 4000000
namespace FranklRecovery.ArcData
private theorem join02node0 :Region (⟨0,1/320⟩:QBox) (⟨1/2,807/1600⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨1/2,807/1600⟩:QBox) (⟨1/2,1607/3200⟩:QBox) (⟨1607/3200,807/1600⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) RecoveredArcBatch083 RecoveredArcBatch084

private theorem join02node1 :Region (⟨0,1/160⟩:QBox) (⟨1/2,807/1600⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨1/2,807/1600⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node0 RecoveredArcBatch085

private theorem join02node2 :Region (⟨0,1/320⟩:QBox) (⟨807/1600,407/800⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨807/1600,407/800⟩:QBox) (⟨807/1600,1621/3200⟩:QBox) (⟨1621/3200,407/800⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) RecoveredArcBatch086 RecoveredArcBatch087

private theorem join02node3 :Region (⟨0,1/160⟩:QBox) (⟨807/1600,407/800⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨807/1600,407/800⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node2 RecoveredArcBatch088

private theorem join02node4 :Region (⟨0,1/160⟩:QBox) (⟨1/2,407/800⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨1/2,407/800⟩:QBox) (⟨1/2,807/1600⟩:QBox) (⟨807/1600,407/800⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node1 join02node3

private theorem join02node5 :Region (⟨0,1/80⟩:QBox) (⟨1/2,407/800⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨1/2,407/800⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node4 RecoveredArcBatch089

private theorem join02node6 :Region (⟨0,1/320⟩:QBox) (⟨407/800,821/1600⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨407/800,821/1600⟩:QBox) (⟨407/800,327/640⟩:QBox) (⟨327/640,821/1600⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) RecoveredArcBatch090 RecoveredArcBatch091

private theorem join02node7 :Region (⟨0,1/160⟩:QBox) (⟨407/800,821/1600⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨407/800,821/1600⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node6 RecoveredArcBatch092

private theorem join02node8 :Region (⟨0,1/320⟩:QBox) (⟨821/1600,207/400⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨821/1600,207/400⟩:QBox) (⟨821/1600,1649/3200⟩:QBox) (⟨1649/3200,207/400⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) RecoveredArcBatch093 RecoveredArcBatch094

private theorem join02node9 :Region (⟨0,1/160⟩:QBox) (⟨821/1600,207/400⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨821/1600,207/400⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node8 RecoveredArcBatch095

private theorem join02node10 :Region (⟨0,1/160⟩:QBox) (⟨407/800,207/400⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨407/800,207/400⟩:QBox) (⟨407/800,821/1600⟩:QBox) (⟨821/1600,207/400⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node7 join02node9

private theorem join02node11 :Region (⟨0,1/80⟩:QBox) (⟨407/800,207/400⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨407/800,207/400⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node10 RecoveredArcBatch096

private theorem join02node12 :Region (⟨0,1/80⟩:QBox) (⟨1/2,207/400⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/80⟩:QBox) (⟨1/2,207/400⟩:QBox) (⟨1/2,407/800⟩:QBox) (⟨407/800,207/400⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node5 join02node11

private theorem join02node13 :Region (⟨0,1/40⟩:QBox) (⟨1/2,207/400⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/40⟩:QBox) (⟨1/2,207/400⟩:QBox) (⟨0,1/80⟩:QBox) (⟨1/80,1/40⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node12 RecoveredArcBatch097

private theorem join02node14 :Region (⟨0,1/320⟩:QBox) (⟨207/400,167/320⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨207/400,167/320⟩:QBox) (⟨207/400,1663/3200⟩:QBox) (⟨1663/3200,167/320⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) RecoveredArcBatch098 RecoveredArcBatch099

private theorem join02node15 :Region (⟨0,1/160⟩:QBox) (⟨207/400,167/320⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨207/400,167/320⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node14 RecoveredArcBatch100

private theorem join02node16 :Region (⟨0,1/320⟩:QBox) (⟨167/320,421/800⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨167/320,421/800⟩:QBox) (⟨167/320,1677/3200⟩:QBox) (⟨1677/3200,421/800⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) RecoveredArcBatch101 RecoveredArcBatch102

private theorem join02node17 :Region (⟨0,1/160⟩:QBox) (⟨167/320,421/800⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨167/320,421/800⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node16 RecoveredArcBatch103

private theorem join02node18 :Region (⟨0,1/160⟩:QBox) (⟨207/400,421/800⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨207/400,421/800⟩:QBox) (⟨207/400,167/320⟩:QBox) (⟨167/320,421/800⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node15 join02node17

private theorem join02node19 :Region (⟨0,1/80⟩:QBox) (⟨207/400,421/800⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨207/400,421/800⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node18 RecoveredArcBatch104

private theorem join02node20 :Region (⟨0,1/320⟩:QBox) (⟨421/800,849/1600⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨421/800,849/1600⟩:QBox) (⟨421/800,1691/3200⟩:QBox) (⟨1691/3200,849/1600⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) RecoveredArcBatch105 RecoveredArcBatch106

private theorem join02node21 :Region (⟨0,1/160⟩:QBox) (⟨421/800,849/1600⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨421/800,849/1600⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node20 RecoveredArcBatch107

private theorem join02node22 :Region (⟨0,1/320⟩:QBox) (⟨849/1600,107/200⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨849/1600,107/200⟩:QBox) (⟨849/1600,341/640⟩:QBox) (⟨341/640,107/200⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) RecoveredArcBatch108 RecoveredArcBatch109

private theorem join02node23 :Region (⟨0,1/160⟩:QBox) (⟨849/1600,107/200⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨849/1600,107/200⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node22 RecoveredArcBatch110

private theorem join02node24 :Region (⟨0,1/160⟩:QBox) (⟨421/800,107/200⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨421/800,107/200⟩:QBox) (⟨421/800,849/1600⟩:QBox) (⟨849/1600,107/200⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node21 join02node23

private theorem join02node25 :Region (⟨0,1/80⟩:QBox) (⟨421/800,107/200⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨421/800,107/200⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node24 RecoveredArcBatch111

private theorem join02node26 :Region (⟨0,1/80⟩:QBox) (⟨207/400,107/200⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/80⟩:QBox) (⟨207/400,107/200⟩:QBox) (⟨207/400,421/800⟩:QBox) (⟨421/800,107/200⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node19 join02node25

private theorem join02node27 :Region (⟨0,1/40⟩:QBox) (⟨207/400,107/200⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/40⟩:QBox) (⟨207/400,107/200⟩:QBox) (⟨0,1/80⟩:QBox) (⟨1/80,1/40⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node26 RecoveredArcBatch112

private theorem join02node28 :Region (⟨0,1/40⟩:QBox) (⟨1/2,107/200⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/40⟩:QBox) (⟨1/2,107/200⟩:QBox) (⟨1/2,207/400⟩:QBox) (⟨207/400,107/200⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node13 join02node27

private theorem join02node29 :Region (⟨0,1/20⟩:QBox) (⟨1/2,107/200⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/20⟩:QBox) (⟨1/2,107/200⟩:QBox) (⟨0,1/40⟩:QBox) (⟨1/40,1/20⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node28 RecoveredArcBatch113

private theorem join02node30 :Region (⟨0,1/320⟩:QBox) (⟨107/200,863/1600⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨107/200,863/1600⟩:QBox) (⟨107/200,1719/3200⟩:QBox) (⟨1719/3200,863/1600⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) RecoveredArcBatch114 RecoveredArcBatch115

private theorem join02node31 :Region (⟨0,1/160⟩:QBox) (⟨107/200,863/1600⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨107/200,863/1600⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node30 RecoveredArcBatch116

private theorem join02node32 :Region (⟨0,1/320⟩:QBox) (⟨863/1600,87/160⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨863/1600,87/160⟩:QBox) (⟨863/1600,1733/3200⟩:QBox) (⟨1733/3200,87/160⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) RecoveredArcBatch117 RecoveredArcBatch118

private theorem join02node33 :Region (⟨0,1/160⟩:QBox) (⟨863/1600,87/160⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨863/1600,87/160⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node32 RecoveredArcBatch119

private theorem join02node34 :Region (⟨0,1/160⟩:QBox) (⟨107/200,87/160⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨107/200,87/160⟩:QBox) (⟨107/200,863/1600⟩:QBox) (⟨863/1600,87/160⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node31 join02node33

private theorem join02node35 :Region (⟨0,1/80⟩:QBox) (⟨107/200,87/160⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨107/200,87/160⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node34 RecoveredArcBatch120

private theorem join02node36 :Region (⟨0,1/320⟩:QBox) (⟨87/160,877/1600⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨87/160,877/1600⟩:QBox) (⟨87/160,1747/3200⟩:QBox) (⟨1747/3200,877/1600⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) RecoveredArcBatch121 RecoveredArcBatch122

private theorem join02node37 :Region (⟨0,1/160⟩:QBox) (⟨87/160,877/1600⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨87/160,877/1600⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node36 RecoveredArcBatch123

private theorem join02node38 :Region (⟨0,1/320⟩:QBox) (⟨877/1600,221/400⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨877/1600,221/400⟩:QBox) (⟨877/1600,1761/3200⟩:QBox) (⟨1761/3200,221/400⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) RecoveredArcBatch124 RecoveredArcBatch125

private theorem join02node39 :Region (⟨0,1/160⟩:QBox) (⟨877/1600,221/400⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨877/1600,221/400⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node38 RecoveredArcBatch126

private theorem join02node40 :Region (⟨0,1/160⟩:QBox) (⟨87/160,221/400⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨87/160,221/400⟩:QBox) (⟨87/160,877/1600⟩:QBox) (⟨877/1600,221/400⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node37 join02node39

private theorem join02node41 :Region (⟨0,1/80⟩:QBox) (⟨87/160,221/400⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨87/160,221/400⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node40 RecoveredArcBatch127

private theorem join02node42 :Region (⟨0,1/80⟩:QBox) (⟨107/200,221/400⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/80⟩:QBox) (⟨107/200,221/400⟩:QBox) (⟨107/200,87/160⟩:QBox) (⟨87/160,221/400⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node35 join02node41

private theorem join02node43 :Region (⟨0,1/40⟩:QBox) (⟨107/200,221/400⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/40⟩:QBox) (⟨107/200,221/400⟩:QBox) (⟨0,1/80⟩:QBox) (⟨1/80,1/40⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node42 RecoveredArcBatch128

private theorem join02node44 :Region (⟨0,1/320⟩:QBox) (⟨221/400,891/1600⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨221/400,891/1600⟩:QBox) (⟨221/400,71/128⟩:QBox) (⟨71/128,891/1600⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) RecoveredArcBatch129 RecoveredArcBatch130

private theorem join02node45 :Region (⟨0,1/160⟩:QBox) (⟨221/400,891/1600⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨221/400,891/1600⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node44 RecoveredArcBatch131

private theorem join02node46 :Region (⟨0,1/320⟩:QBox) (⟨891/1600,449/800⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨891/1600,449/800⟩:QBox) (⟨891/1600,1789/3200⟩:QBox) (⟨1789/3200,449/800⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) RecoveredArcBatch132 RecoveredArcBatch133

private theorem join02node47 :Region (⟨0,1/160⟩:QBox) (⟨891/1600,449/800⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨891/1600,449/800⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node46 RecoveredArcBatch134

private theorem join02node48 :Region (⟨0,1/160⟩:QBox) (⟨221/400,449/800⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨221/400,449/800⟩:QBox) (⟨221/400,891/1600⟩:QBox) (⟨891/1600,449/800⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node45 join02node47

private theorem join02node49 :Region (⟨0,1/80⟩:QBox) (⟨221/400,449/800⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨221/400,449/800⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node48 RecoveredArcBatch135

private theorem join02node50 :Region (⟨0,1/320⟩:QBox) (⟨449/800,181/320⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨449/800,181/320⟩:QBox) (⟨449/800,1803/3200⟩:QBox) (⟨1803/3200,181/320⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) RecoveredArcBatch136 RecoveredArcBatch137

private theorem join02node51 :Region (⟨0,1/160⟩:QBox) (⟨449/800,181/320⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨449/800,181/320⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node50 RecoveredArcBatch138

private theorem join02node52 :Region (⟨0,1/320⟩:QBox) (⟨181/320,57/100⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨181/320,57/100⟩:QBox) (⟨181/320,1817/3200⟩:QBox) (⟨1817/3200,57/100⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) RecoveredArcBatch139 RecoveredArcBatch140

private theorem join02node53 :Region (⟨0,1/160⟩:QBox) (⟨181/320,57/100⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨181/320,57/100⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node52 RecoveredArcBatch141

private theorem join02node54 :Region (⟨0,1/160⟩:QBox) (⟨449/800,57/100⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨449/800,57/100⟩:QBox) (⟨449/800,181/320⟩:QBox) (⟨181/320,57/100⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node51 join02node53

private theorem join02node55 :Region (⟨0,1/80⟩:QBox) (⟨449/800,57/100⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨449/800,57/100⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node54 RecoveredArcBatch142

private theorem join02node56 :Region (⟨0,1/80⟩:QBox) (⟨221/400,57/100⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/80⟩:QBox) (⟨221/400,57/100⟩:QBox) (⟨221/400,449/800⟩:QBox) (⟨449/800,57/100⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node49 join02node55

private theorem join02node57 :Region (⟨0,1/40⟩:QBox) (⟨221/400,57/100⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/40⟩:QBox) (⟨221/400,57/100⟩:QBox) (⟨0,1/80⟩:QBox) (⟨1/80,1/40⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node56 RecoveredArcBatch143

private theorem join02node58 :Region (⟨0,1/40⟩:QBox) (⟨107/200,57/100⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/40⟩:QBox) (⟨107/200,57/100⟩:QBox) (⟨107/200,221/400⟩:QBox) (⟨221/400,57/100⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node43 join02node57

private theorem join02node59 :Region (⟨0,1/20⟩:QBox) (⟨107/200,57/100⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/20⟩:QBox) (⟨107/200,57/100⟩:QBox) (⟨0,1/40⟩:QBox) (⟨1/40,1/20⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node58 RecoveredArcBatch144

private theorem join02node60 :Region (⟨0,1/20⟩:QBox) (⟨1/2,57/100⟩:QBox) .base .calibrated :=
  exact_join_y (⟨0,1/20⟩:QBox) (⟨1/2,57/100⟩:QBox) (⟨1/2,107/200⟩:QBox) (⟨107/200,57/100⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node29 join02node59

private theorem join02node61 :Region (⟨1/20,1/10⟩:QBox) (⟨1/2,57/100⟩:QBox) .base .calibrated :=
  exact_join_y (⟨1/20,1/10⟩:QBox) (⟨1/2,57/100⟩:QBox) (⟨1/2,107/200⟩:QBox) (⟨107/200,57/100⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) RecoveredArcBatch145 RecoveredArcBatch146

private theorem join02node62 :Region (⟨0,1/10⟩:QBox) (⟨1/2,57/100⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/10⟩:QBox) (⟨1/2,57/100⟩:QBox) (⟨0,1/20⟩:QBox) (⟨1/20,1/10⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node60 join02node61

private theorem join02node63 :Region (⟨1/10,1/5⟩:QBox) (⟨1/2,57/100⟩:QBox) .base .calibrated :=
  exact_join_x (⟨1/10,1/5⟩:QBox) (⟨1/2,57/100⟩:QBox) (⟨1/10,3/20⟩:QBox) (⟨3/20,1/5⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) RecoveredArcBatch147 RecoveredArcBatch148

private theorem join02node64 :Region (⟨0,1/5⟩:QBox) (⟨1/2,57/100⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,1/5⟩:QBox) (⟨1/2,57/100⟩:QBox) (⟨0,1/10⟩:QBox) (⟨1/10,1/5⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node62 join02node63

private theorem join02node65 :Region (⟨1/5,3/10⟩:QBox) (⟨1/2,57/100⟩:QBox) .base .calibrated :=
  exact_join_x (⟨1/5,3/10⟩:QBox) (⟨1/2,57/100⟩:QBox) (⟨1/5,1/4⟩:QBox) (⟨1/4,3/10⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) RecoveredArcBatch149 RecoveredArcBatch150

private theorem join02node66 :Region (⟨3/10,2/5⟩:QBox) (⟨1/2,57/100⟩:QBox) .base .calibrated :=
  exact_join_x (⟨3/10,2/5⟩:QBox) (⟨1/2,57/100⟩:QBox) (⟨3/10,7/20⟩:QBox) (⟨7/20,2/5⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) RecoveredArcBatch151 RecoveredArcBatch152

private theorem join02node67 :Region (⟨1/5,2/5⟩:QBox) (⟨1/2,57/100⟩:QBox) .base .calibrated :=
  exact_join_x (⟨1/5,2/5⟩:QBox) (⟨1/2,57/100⟩:QBox) (⟨1/5,3/10⟩:QBox) (⟨3/10,2/5⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node65 join02node66

private theorem join02node68 :Region (⟨0,2/5⟩:QBox) (⟨1/2,57/100⟩:QBox) .base .calibrated :=
  exact_join_x (⟨0,2/5⟩:QBox) (⟨1/2,57/100⟩:QBox) (⟨0,1/5⟩:QBox) (⟨1/5,2/5⟩:QBox) .base .calibrated (by decide +kernel) (by decide +kernel) join02node64 join02node67

theorem RecoveredArcPiece02 :piece 0 2 :=by
  change Region (⟨0,2/5⟩:QBox) (⟨1/2,57/100⟩:QBox) .base .calibrated
  exact join02node68
#print axioms RecoveredArcPiece02
end FranklRecovery.ArcData
