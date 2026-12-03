import RecoveredArcExactJoin
import RecoveredArcGroup038
import RecoveredArcGroup039
import RecoveredArcGroup040
import RecoveredArcGroup041
import RecoveredArcGroup042
import RecoveredArcGroup043
import RecoveredArcGroup044
import RecoveredArcGroup045
import RecoveredArcGroup046
import RecoveredArcGroup047
import RecoveredArcGroup048
import RecoveredArcGroup049
import RecoveredArcGroup050
import RecoveredArcGroup051
import RecoveredArcGroup052
import RecoveredArcGroup053
import RecoveredArcGroup054
import RecoveredArcGroup055
import RecoveredArcGroup056
import RecoveredArcGroup057
import RecoveredArcGroup058
import RecoveredArcGroup059
import RecoveredArcGroup060
import RecoveredArcGroup061
import RecoveredArcGroup062
import RecoveredArcGroup063
import RecoveredArcGroup064
import RecoveredArcGroup065
import RecoveredArcGroup066
import RecoveredArcGroup067
import RecoveredArcGroup068
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxHeartbeats 4000000
namespace FranklRecovery.ArcData
private theorem join03node0 :Region (⟨0,1/320⟩:QBox) (⟨57/100,3673/6400⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨57/100,3673/6400⟩:QBox) (⟨57/100,7321/12800⟩:QBox) (⟨7321/12800,3673/6400⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch153 RecoveredArcBatch154

private theorem join03node1 :Region (⟨0,1/160⟩:QBox) (⟨57/100,3673/6400⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨57/100,3673/6400⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node0 RecoveredArcBatch155

private theorem join03node2 :Region (⟨0,1/320⟩:QBox) (⟨3673/6400,1849/3200⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨3673/6400,1849/3200⟩:QBox) (⟨3673/6400,7371/12800⟩:QBox) (⟨7371/12800,1849/3200⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch156 RecoveredArcBatch157

private theorem join03node3 :Region (⟨0,1/160⟩:QBox) (⟨3673/6400,1849/3200⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨3673/6400,1849/3200⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node2 RecoveredArcBatch158

private theorem join03node4 :Region (⟨0,1/160⟩:QBox) (⟨57/100,1849/3200⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨57/100,1849/3200⟩:QBox) (⟨57/100,3673/6400⟩:QBox) (⟨3673/6400,1849/3200⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node1 join03node3

private theorem join03node5 :Region (⟨0,1/80⟩:QBox) (⟨57/100,1849/3200⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨57/100,1849/3200⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node4 RecoveredArcBatch159

private theorem join03node6 :Region (⟨0,1/320⟩:QBox) (⟨1849/3200,3723/6400⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨1849/3200,3723/6400⟩:QBox) (⟨1849/3200,7421/12800⟩:QBox) (⟨7421/12800,3723/6400⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch160 RecoveredArcBatch161

private theorem join03node7 :Region (⟨0,1/160⟩:QBox) (⟨1849/3200,3723/6400⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨1849/3200,3723/6400⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node6 RecoveredArcBatch162

private theorem join03node8 :Region (⟨0,1/320⟩:QBox) (⟨3723/6400,937/1600⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨3723/6400,937/1600⟩:QBox) (⟨3723/6400,7471/12800⟩:QBox) (⟨7471/12800,937/1600⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch163 RecoveredArcBatch164

private theorem join03node9 :Region (⟨0,1/160⟩:QBox) (⟨3723/6400,937/1600⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨3723/6400,937/1600⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node8 RecoveredArcBatch165

private theorem join03node10 :Region (⟨0,1/160⟩:QBox) (⟨1849/3200,937/1600⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨1849/3200,937/1600⟩:QBox) (⟨1849/3200,3723/6400⟩:QBox) (⟨3723/6400,937/1600⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node7 join03node9

private theorem join03node11 :Region (⟨0,1/80⟩:QBox) (⟨1849/3200,937/1600⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨1849/3200,937/1600⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node10 RecoveredArcBatch166

private theorem join03node12 :Region (⟨0,1/80⟩:QBox) (⟨57/100,937/1600⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/80⟩:QBox) (⟨57/100,937/1600⟩:QBox) (⟨57/100,1849/3200⟩:QBox) (⟨1849/3200,937/1600⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node5 join03node11

private theorem join03node13 :Region (⟨0,1/40⟩:QBox) (⟨57/100,937/1600⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/40⟩:QBox) (⟨57/100,937/1600⟩:QBox) (⟨0,1/80⟩:QBox) (⟨1/80,1/40⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node12 RecoveredArcBatch167

private theorem join03node14 :Region (⟨0,1/320⟩:QBox) (⟨937/1600,3773/6400⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨937/1600,3773/6400⟩:QBox) (⟨937/1600,7521/12800⟩:QBox) (⟨7521/12800,3773/6400⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch168 RecoveredArcBatch169

private theorem join03node15 :Region (⟨0,1/160⟩:QBox) (⟨937/1600,3773/6400⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨937/1600,3773/6400⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node14 RecoveredArcBatch170

private theorem join03node16 :Region (⟨0,1/320⟩:QBox) (⟨3773/6400,1899/3200⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨3773/6400,1899/3200⟩:QBox) (⟨3773/6400,7571/12800⟩:QBox) (⟨7571/12800,1899/3200⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch171 RecoveredArcBatch172

private theorem join03node17 :Region (⟨0,1/160⟩:QBox) (⟨3773/6400,1899/3200⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨3773/6400,1899/3200⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node16 RecoveredArcBatch173

private theorem join03node18 :Region (⟨0,1/160⟩:QBox) (⟨937/1600,1899/3200⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨937/1600,1899/3200⟩:QBox) (⟨937/1600,3773/6400⟩:QBox) (⟨3773/6400,1899/3200⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node15 join03node17

private theorem join03node19 :Region (⟨0,1/80⟩:QBox) (⟨937/1600,1899/3200⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨937/1600,1899/3200⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node18 RecoveredArcBatch174

private theorem join03node20 :Region (⟨0,1/320⟩:QBox) (⟨1899/3200,3823/6400⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨1899/3200,3823/6400⟩:QBox) (⟨1899/3200,7621/12800⟩:QBox) (⟨7621/12800,3823/6400⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch175 RecoveredArcBatch176

private theorem join03node21 :Region (⟨0,1/160⟩:QBox) (⟨1899/3200,3823/6400⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨1899/3200,3823/6400⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node20 RecoveredArcBatch177

private theorem join03node22 :Region (⟨0,1/320⟩:QBox) (⟨3823/6400,481/800⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨3823/6400,481/800⟩:QBox) (⟨3823/6400,7671/12800⟩:QBox) (⟨7671/12800,481/800⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch178 RecoveredArcBatch179

private theorem join03node23 :Region (⟨0,1/160⟩:QBox) (⟨3823/6400,481/800⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨3823/6400,481/800⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node22 RecoveredArcBatch180

private theorem join03node24 :Region (⟨0,1/160⟩:QBox) (⟨1899/3200,481/800⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨1899/3200,481/800⟩:QBox) (⟨1899/3200,3823/6400⟩:QBox) (⟨3823/6400,481/800⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node21 join03node23

private theorem join03node25 :Region (⟨0,1/80⟩:QBox) (⟨1899/3200,481/800⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨1899/3200,481/800⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node24 RecoveredArcBatch181

private theorem join03node26 :Region (⟨0,1/80⟩:QBox) (⟨937/1600,481/800⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/80⟩:QBox) (⟨937/1600,481/800⟩:QBox) (⟨937/1600,1899/3200⟩:QBox) (⟨1899/3200,481/800⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node19 join03node25

private theorem join03node27 :Region (⟨0,1/40⟩:QBox) (⟨937/1600,481/800⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/40⟩:QBox) (⟨937/1600,481/800⟩:QBox) (⟨0,1/80⟩:QBox) (⟨1/80,1/40⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node26 RecoveredArcBatch182

private theorem join03node28 :Region (⟨0,1/40⟩:QBox) (⟨57/100,481/800⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/40⟩:QBox) (⟨57/100,481/800⟩:QBox) (⟨57/100,937/1600⟩:QBox) (⟨937/1600,481/800⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node13 join03node27

private theorem join03node29 :Region (⟨0,1/20⟩:QBox) (⟨57/100,481/800⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/20⟩:QBox) (⟨57/100,481/800⟩:QBox) (⟨0,1/40⟩:QBox) (⟨1/40,1/20⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node28 RecoveredArcBatch183

private theorem join03node30 :Region (⟨0,1/320⟩:QBox) (⟨481/800,3873/6400⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨481/800,3873/6400⟩:QBox) (⟨481/800,7721/12800⟩:QBox) (⟨7721/12800,3873/6400⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch184 RecoveredArcBatch185

private theorem join03node31 :Region (⟨0,1/160⟩:QBox) (⟨481/800,3873/6400⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨481/800,3873/6400⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node30 RecoveredArcBatch186

private theorem join03node32 :Region (⟨0,1/320⟩:QBox) (⟨3873/6400,1949/3200⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨3873/6400,1949/3200⟩:QBox) (⟨3873/6400,7771/12800⟩:QBox) (⟨7771/12800,1949/3200⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch187 RecoveredArcBatch188

private theorem join03node33 :Region (⟨0,1/160⟩:QBox) (⟨3873/6400,1949/3200⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨3873/6400,1949/3200⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node32 RecoveredArcBatch189

private theorem join03node34 :Region (⟨0,1/160⟩:QBox) (⟨481/800,1949/3200⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨481/800,1949/3200⟩:QBox) (⟨481/800,3873/6400⟩:QBox) (⟨3873/6400,1949/3200⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node31 join03node33

private theorem join03node35 :Region (⟨0,1/80⟩:QBox) (⟨481/800,1949/3200⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨481/800,1949/3200⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node34 RecoveredArcBatch190

private theorem join03node36 :Region (⟨0,1/320⟩:QBox) (⟨1949/3200,3923/6400⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨1949/3200,3923/6400⟩:QBox) (⟨1949/3200,7821/12800⟩:QBox) (⟨7821/12800,3923/6400⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch191 RecoveredArcBatch192

private theorem join03node37 :Region (⟨0,1/160⟩:QBox) (⟨1949/3200,3923/6400⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨1949/3200,3923/6400⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node36 RecoveredArcBatch193

private theorem join03node38 :Region (⟨0,1/320⟩:QBox) (⟨3923/6400,987/1600⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨3923/6400,987/1600⟩:QBox) (⟨3923/6400,7871/12800⟩:QBox) (⟨7871/12800,987/1600⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch194 RecoveredArcBatch195

private theorem join03node39 :Region (⟨0,1/160⟩:QBox) (⟨3923/6400,987/1600⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨3923/6400,987/1600⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node38 RecoveredArcBatch196

private theorem join03node40 :Region (⟨0,1/160⟩:QBox) (⟨1949/3200,987/1600⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨1949/3200,987/1600⟩:QBox) (⟨1949/3200,3923/6400⟩:QBox) (⟨3923/6400,987/1600⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node37 join03node39

private theorem join03node41 :Region (⟨0,1/80⟩:QBox) (⟨1949/3200,987/1600⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨1949/3200,987/1600⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node40 RecoveredArcBatch197

private theorem join03node42 :Region (⟨0,1/80⟩:QBox) (⟨481/800,987/1600⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/80⟩:QBox) (⟨481/800,987/1600⟩:QBox) (⟨481/800,1949/3200⟩:QBox) (⟨1949/3200,987/1600⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node35 join03node41

private theorem join03node43 :Region (⟨0,1/40⟩:QBox) (⟨481/800,987/1600⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/40⟩:QBox) (⟨481/800,987/1600⟩:QBox) (⟨0,1/80⟩:QBox) (⟨1/80,1/40⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node42 RecoveredArcBatch198

private theorem join03node44 :Region (⟨0,1/320⟩:QBox) (⟨987/1600,3973/6400⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨987/1600,3973/6400⟩:QBox) (⟨987/1600,7921/12800⟩:QBox) (⟨7921/12800,3973/6400⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch199 RecoveredArcBatch200

private theorem join03node45 :Region (⟨0,1/160⟩:QBox) (⟨987/1600,3973/6400⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨987/1600,3973/6400⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node44 RecoveredArcBatch201

private theorem join03node46 :Region (⟨0,1/320⟩:QBox) (⟨3973/6400,1999/3200⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨3973/6400,1999/3200⟩:QBox) (⟨3973/6400,7971/12800⟩:QBox) (⟨7971/12800,1999/3200⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch202 RecoveredArcBatch203

private theorem join03node47 :Region (⟨0,1/160⟩:QBox) (⟨3973/6400,1999/3200⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨3973/6400,1999/3200⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node46 RecoveredArcBatch204

private theorem join03node48 :Region (⟨0,1/160⟩:QBox) (⟨987/1600,1999/3200⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨987/1600,1999/3200⟩:QBox) (⟨987/1600,3973/6400⟩:QBox) (⟨3973/6400,1999/3200⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node45 join03node47

private theorem join03node49 :Region (⟨0,1/80⟩:QBox) (⟨987/1600,1999/3200⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨987/1600,1999/3200⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node48 RecoveredArcBatch205

private theorem join03node50 :Region (⟨0,1/320⟩:QBox) (⟨1999/3200,4023/6400⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨1999/3200,4023/6400⟩:QBox) (⟨1999/3200,8021/12800⟩:QBox) (⟨8021/12800,4023/6400⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch206 RecoveredArcBatch207

private theorem join03node51 :Region (⟨0,1/160⟩:QBox) (⟨1999/3200,4023/6400⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨1999/3200,4023/6400⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node50 RecoveredArcBatch208

private theorem join03node52 :Region (⟨0,1/320⟩:QBox) (⟨4023/6400,253/400⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨4023/6400,253/400⟩:QBox) (⟨4023/6400,8071/12800⟩:QBox) (⟨8071/12800,253/400⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch209 RecoveredArcBatch210

private theorem join03node53 :Region (⟨0,1/160⟩:QBox) (⟨4023/6400,253/400⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨4023/6400,253/400⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node52 RecoveredArcBatch211

private theorem join03node54 :Region (⟨0,1/160⟩:QBox) (⟨1999/3200,253/400⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨1999/3200,253/400⟩:QBox) (⟨1999/3200,4023/6400⟩:QBox) (⟨4023/6400,253/400⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node51 join03node53

private theorem join03node55 :Region (⟨0,1/80⟩:QBox) (⟨1999/3200,253/400⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨1999/3200,253/400⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node54 RecoveredArcBatch212

private theorem join03node56 :Region (⟨0,1/80⟩:QBox) (⟨987/1600,253/400⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/80⟩:QBox) (⟨987/1600,253/400⟩:QBox) (⟨987/1600,1999/3200⟩:QBox) (⟨1999/3200,253/400⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node49 join03node55

private theorem join03node57 :Region (⟨0,1/40⟩:QBox) (⟨987/1600,253/400⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/40⟩:QBox) (⟨987/1600,253/400⟩:QBox) (⟨0,1/80⟩:QBox) (⟨1/80,1/40⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node56 RecoveredArcBatch213

private theorem join03node58 :Region (⟨0,1/40⟩:QBox) (⟨481/800,253/400⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/40⟩:QBox) (⟨481/800,253/400⟩:QBox) (⟨481/800,987/1600⟩:QBox) (⟨987/1600,253/400⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node43 join03node57

private theorem join03node59 :Region (⟨0,1/20⟩:QBox) (⟨481/800,253/400⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/20⟩:QBox) (⟨481/800,253/400⟩:QBox) (⟨0,1/40⟩:QBox) (⟨1/40,1/20⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node58 RecoveredArcBatch214

private theorem join03node60 :Region (⟨0,1/20⟩:QBox) (⟨57/100,253/400⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/20⟩:QBox) (⟨57/100,253/400⟩:QBox) (⟨57/100,481/800⟩:QBox) (⟨481/800,253/400⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node29 join03node59

private theorem join03node61 :Region (⟨0,1/10⟩:QBox) (⟨57/100,253/400⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/10⟩:QBox) (⟨57/100,253/400⟩:QBox) (⟨0,1/20⟩:QBox) (⟨1/20,1/10⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node60 RecoveredArcBatch215

private theorem join03node62 :Region (⟨0,1/320⟩:QBox) (⟨253/400,4073/6400⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨253/400,4073/6400⟩:QBox) (⟨253/400,8121/12800⟩:QBox) (⟨8121/12800,4073/6400⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch216 RecoveredArcBatch217

private theorem join03node63 :Region (⟨0,1/160⟩:QBox) (⟨253/400,4073/6400⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨253/400,4073/6400⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node62 RecoveredArcBatch218

private theorem join03node64 :Region (⟨0,1/320⟩:QBox) (⟨4073/6400,2049/3200⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨4073/6400,2049/3200⟩:QBox) (⟨4073/6400,8171/12800⟩:QBox) (⟨8171/12800,2049/3200⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch219 RecoveredArcBatch220

private theorem join03node65 :Region (⟨0,1/160⟩:QBox) (⟨4073/6400,2049/3200⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨4073/6400,2049/3200⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node64 RecoveredArcBatch221

private theorem join03node66 :Region (⟨0,1/160⟩:QBox) (⟨253/400,2049/3200⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨253/400,2049/3200⟩:QBox) (⟨253/400,4073/6400⟩:QBox) (⟨4073/6400,2049/3200⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node63 join03node65

private theorem join03node67 :Region (⟨0,1/80⟩:QBox) (⟨253/400,2049/3200⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨253/400,2049/3200⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node66 RecoveredArcBatch222

private theorem join03node68 :Region (⟨0,1/320⟩:QBox) (⟨2049/3200,4123/6400⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨2049/3200,4123/6400⟩:QBox) (⟨2049/3200,8221/12800⟩:QBox) (⟨8221/12800,4123/6400⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch223 RecoveredArcBatch224

private theorem join03node69 :Region (⟨0,1/160⟩:QBox) (⟨2049/3200,4123/6400⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨2049/3200,4123/6400⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node68 RecoveredArcBatch225

private theorem join03node70 :Region (⟨0,1/320⟩:QBox) (⟨4123/6400,1037/1600⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨4123/6400,1037/1600⟩:QBox) (⟨4123/6400,8271/12800⟩:QBox) (⟨8271/12800,1037/1600⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch226 RecoveredArcBatch227

private theorem join03node71 :Region (⟨0,1/160⟩:QBox) (⟨4123/6400,1037/1600⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨4123/6400,1037/1600⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node70 RecoveredArcBatch228

private theorem join03node72 :Region (⟨0,1/160⟩:QBox) (⟨2049/3200,1037/1600⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨2049/3200,1037/1600⟩:QBox) (⟨2049/3200,4123/6400⟩:QBox) (⟨4123/6400,1037/1600⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node69 join03node71

private theorem join03node73 :Region (⟨0,1/80⟩:QBox) (⟨2049/3200,1037/1600⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨2049/3200,1037/1600⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node72 RecoveredArcBatch229

private theorem join03node74 :Region (⟨0,1/80⟩:QBox) (⟨253/400,1037/1600⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/80⟩:QBox) (⟨253/400,1037/1600⟩:QBox) (⟨253/400,2049/3200⟩:QBox) (⟨2049/3200,1037/1600⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node67 join03node73

private theorem join03node75 :Region (⟨0,1/40⟩:QBox) (⟨253/400,1037/1600⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/40⟩:QBox) (⟨253/400,1037/1600⟩:QBox) (⟨0,1/80⟩:QBox) (⟨1/80,1/40⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node74 RecoveredArcBatch230

private theorem join03node76 :Region (⟨0,1/320⟩:QBox) (⟨1037/1600,4173/6400⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨1037/1600,4173/6400⟩:QBox) (⟨1037/1600,8321/12800⟩:QBox) (⟨8321/12800,4173/6400⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch231 RecoveredArcBatch232

private theorem join03node77 :Region (⟨0,1/160⟩:QBox) (⟨1037/1600,4173/6400⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨1037/1600,4173/6400⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node76 RecoveredArcBatch233

private theorem join03node78 :Region (⟨0,1/320⟩:QBox) (⟨4173/6400,2099/3200⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨4173/6400,2099/3200⟩:QBox) (⟨4173/6400,8371/12800⟩:QBox) (⟨8371/12800,2099/3200⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch234 RecoveredArcBatch235

private theorem join03node79 :Region (⟨0,1/160⟩:QBox) (⟨4173/6400,2099/3200⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨4173/6400,2099/3200⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node78 RecoveredArcBatch236

private theorem join03node80 :Region (⟨0,1/160⟩:QBox) (⟨1037/1600,2099/3200⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨1037/1600,2099/3200⟩:QBox) (⟨1037/1600,4173/6400⟩:QBox) (⟨4173/6400,2099/3200⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node77 join03node79

private theorem join03node81 :Region (⟨0,1/80⟩:QBox) (⟨1037/1600,2099/3200⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨1037/1600,2099/3200⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node80 RecoveredArcBatch237

private theorem join03node82 :Region (⟨0,1/320⟩:QBox) (⟨2099/3200,4223/6400⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨2099/3200,4223/6400⟩:QBox) (⟨2099/3200,8421/12800⟩:QBox) (⟨8421/12800,4223/6400⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch238 RecoveredArcBatch239

private theorem join03node83 :Region (⟨0,1/160⟩:QBox) (⟨2099/3200,4223/6400⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨2099/3200,4223/6400⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node82 RecoveredArcBatch240

private theorem join03node84 :Region (⟨0,1/320⟩:QBox) (⟨4223/6400,531/800⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨4223/6400,531/800⟩:QBox) (⟨4223/6400,8471/12800⟩:QBox) (⟨8471/12800,531/800⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch241 RecoveredArcBatch242

private theorem join03node85 :Region (⟨0,1/160⟩:QBox) (⟨4223/6400,531/800⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨4223/6400,531/800⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node84 RecoveredArcBatch243

private theorem join03node86 :Region (⟨0,1/160⟩:QBox) (⟨2099/3200,531/800⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨2099/3200,531/800⟩:QBox) (⟨2099/3200,4223/6400⟩:QBox) (⟨4223/6400,531/800⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node83 join03node85

private theorem join03node87 :Region (⟨0,1/80⟩:QBox) (⟨2099/3200,531/800⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨2099/3200,531/800⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node86 RecoveredArcBatch244

private theorem join03node88 :Region (⟨0,1/80⟩:QBox) (⟨1037/1600,531/800⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/80⟩:QBox) (⟨1037/1600,531/800⟩:QBox) (⟨1037/1600,2099/3200⟩:QBox) (⟨2099/3200,531/800⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node81 join03node87

private theorem join03node89 :Region (⟨0,1/40⟩:QBox) (⟨1037/1600,531/800⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/40⟩:QBox) (⟨1037/1600,531/800⟩:QBox) (⟨0,1/80⟩:QBox) (⟨1/80,1/40⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node88 RecoveredArcBatch245

private theorem join03node90 :Region (⟨0,1/40⟩:QBox) (⟨253/400,531/800⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/40⟩:QBox) (⟨253/400,531/800⟩:QBox) (⟨253/400,1037/1600⟩:QBox) (⟨1037/1600,531/800⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node75 join03node89

private theorem join03node91 :Region (⟨0,1/20⟩:QBox) (⟨253/400,531/800⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/20⟩:QBox) (⟨253/400,531/800⟩:QBox) (⟨0,1/40⟩:QBox) (⟨1/40,1/20⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node90 RecoveredArcBatch246

private theorem join03node92 :Region (⟨0,1/320⟩:QBox) (⟨531/800,4273/6400⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨531/800,4273/6400⟩:QBox) (⟨531/800,8521/12800⟩:QBox) (⟨8521/12800,4273/6400⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch247 RecoveredArcBatch248

private theorem join03node93 :Region (⟨0,1/160⟩:QBox) (⟨531/800,4273/6400⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨531/800,4273/6400⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node92 RecoveredArcBatch249

private theorem join03node94 :Region (⟨0,1/320⟩:QBox) (⟨4273/6400,2149/3200⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨4273/6400,2149/3200⟩:QBox) (⟨4273/6400,8571/12800⟩:QBox) (⟨8571/12800,2149/3200⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch250 RecoveredArcBatch251

private theorem join03node95 :Region (⟨0,1/160⟩:QBox) (⟨4273/6400,2149/3200⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨4273/6400,2149/3200⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node94 RecoveredArcBatch252

private theorem join03node96 :Region (⟨0,1/160⟩:QBox) (⟨531/800,2149/3200⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨531/800,2149/3200⟩:QBox) (⟨531/800,4273/6400⟩:QBox) (⟨4273/6400,2149/3200⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node93 join03node95

private theorem join03node97 :Region (⟨0,1/80⟩:QBox) (⟨531/800,2149/3200⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨531/800,2149/3200⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node96 RecoveredArcBatch253

private theorem join03node98 :Region (⟨0,1/320⟩:QBox) (⟨2149/3200,4323/6400⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨2149/3200,4323/6400⟩:QBox) (⟨2149/3200,8621/12800⟩:QBox) (⟨8621/12800,4323/6400⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch254 RecoveredArcBatch255

private theorem join03node99 :Region (⟨0,1/160⟩:QBox) (⟨2149/3200,4323/6400⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨2149/3200,4323/6400⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node98 RecoveredArcBatch256

private theorem join03node100 :Region (⟨0,1/320⟩:QBox) (⟨4323/6400,1087/1600⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨4323/6400,1087/1600⟩:QBox) (⟨4323/6400,8671/12800⟩:QBox) (⟨8671/12800,1087/1600⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch257 RecoveredArcBatch258

private theorem join03node101 :Region (⟨0,1/160⟩:QBox) (⟨4323/6400,1087/1600⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨4323/6400,1087/1600⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node100 RecoveredArcBatch259

private theorem join03node102 :Region (⟨0,1/160⟩:QBox) (⟨2149/3200,1087/1600⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨2149/3200,1087/1600⟩:QBox) (⟨2149/3200,4323/6400⟩:QBox) (⟨4323/6400,1087/1600⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node99 join03node101

private theorem join03node103 :Region (⟨0,1/80⟩:QBox) (⟨2149/3200,1087/1600⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨2149/3200,1087/1600⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node102 RecoveredArcBatch260

private theorem join03node104 :Region (⟨0,1/80⟩:QBox) (⟨531/800,1087/1600⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/80⟩:QBox) (⟨531/800,1087/1600⟩:QBox) (⟨531/800,2149/3200⟩:QBox) (⟨2149/3200,1087/1600⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node97 join03node103

private theorem join03node105 :Region (⟨0,1/40⟩:QBox) (⟨531/800,1087/1600⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/40⟩:QBox) (⟨531/800,1087/1600⟩:QBox) (⟨0,1/80⟩:QBox) (⟨1/80,1/40⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node104 RecoveredArcBatch261

private theorem join03node106 :Region (⟨0,1/320⟩:QBox) (⟨1087/1600,4373/6400⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨1087/1600,4373/6400⟩:QBox) (⟨1087/1600,8721/12800⟩:QBox) (⟨8721/12800,4373/6400⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch262 RecoveredArcBatch263

private theorem join03node107 :Region (⟨0,1/160⟩:QBox) (⟨1087/1600,4373/6400⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨1087/1600,4373/6400⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node106 RecoveredArcBatch264

private theorem join03node108 :Region (⟨0,1/320⟩:QBox) (⟨4373/6400,2199/3200⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨4373/6400,2199/3200⟩:QBox) (⟨4373/6400,8771/12800⟩:QBox) (⟨8771/12800,2199/3200⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch265 RecoveredArcBatch266

private theorem join03node109 :Region (⟨0,1/160⟩:QBox) (⟨4373/6400,2199/3200⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨4373/6400,2199/3200⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node108 RecoveredArcBatch267

private theorem join03node110 :Region (⟨0,1/160⟩:QBox) (⟨1087/1600,2199/3200⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨1087/1600,2199/3200⟩:QBox) (⟨1087/1600,4373/6400⟩:QBox) (⟨4373/6400,2199/3200⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node107 join03node109

private theorem join03node111 :Region (⟨0,1/80⟩:QBox) (⟨1087/1600,2199/3200⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨1087/1600,2199/3200⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node110 RecoveredArcBatch268

private theorem join03node112 :Region (⟨0,1/320⟩:QBox) (⟨2199/3200,4423/6400⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨2199/3200,4423/6400⟩:QBox) (⟨2199/3200,8821/12800⟩:QBox) (⟨8821/12800,4423/6400⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch269 RecoveredArcBatch270

private theorem join03node113 :Region (⟨0,1/160⟩:QBox) (⟨2199/3200,4423/6400⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨2199/3200,4423/6400⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node112 RecoveredArcBatch271

private theorem join03node114 :Region (⟨0,1/320⟩:QBox) (⟨4423/6400,139/200⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨4423/6400,139/200⟩:QBox) (⟨4423/6400,8871/12800⟩:QBox) (⟨8871/12800,139/200⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch272 RecoveredArcBatch273

private theorem join03node115 :Region (⟨0,1/160⟩:QBox) (⟨4423/6400,139/200⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨4423/6400,139/200⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node114 RecoveredArcBatch274

private theorem join03node116 :Region (⟨0,1/160⟩:QBox) (⟨2199/3200,139/200⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨2199/3200,139/200⟩:QBox) (⟨2199/3200,4423/6400⟩:QBox) (⟨4423/6400,139/200⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node113 join03node115

private theorem join03node117 :Region (⟨0,1/80⟩:QBox) (⟨2199/3200,139/200⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨2199/3200,139/200⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node116 RecoveredArcBatch275

private theorem join03node118 :Region (⟨0,1/80⟩:QBox) (⟨1087/1600,139/200⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/80⟩:QBox) (⟨1087/1600,139/200⟩:QBox) (⟨1087/1600,2199/3200⟩:QBox) (⟨2199/3200,139/200⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node111 join03node117

private theorem join03node119 :Region (⟨0,1/40⟩:QBox) (⟨1087/1600,139/200⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/40⟩:QBox) (⟨1087/1600,139/200⟩:QBox) (⟨0,1/80⟩:QBox) (⟨1/80,1/40⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node118 RecoveredArcBatch276

private theorem join03node120 :Region (⟨0,1/40⟩:QBox) (⟨531/800,139/200⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/40⟩:QBox) (⟨531/800,139/200⟩:QBox) (⟨531/800,1087/1600⟩:QBox) (⟨1087/1600,139/200⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node105 join03node119

private theorem join03node121 :Region (⟨0,1/20⟩:QBox) (⟨531/800,139/200⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/20⟩:QBox) (⟨531/800,139/200⟩:QBox) (⟨0,1/40⟩:QBox) (⟨1/40,1/20⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node120 RecoveredArcBatch277

private theorem join03node122 :Region (⟨0,1/20⟩:QBox) (⟨253/400,139/200⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/20⟩:QBox) (⟨253/400,139/200⟩:QBox) (⟨253/400,531/800⟩:QBox) (⟨531/800,139/200⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node91 join03node121

private theorem join03node123 :Region (⟨0,1/10⟩:QBox) (⟨253/400,139/200⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/10⟩:QBox) (⟨253/400,139/200⟩:QBox) (⟨0,1/20⟩:QBox) (⟨1/20,1/10⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node122 RecoveredArcBatch278

private theorem join03node124 :Region (⟨0,1/10⟩:QBox) (⟨57/100,139/200⟩:QBox) .base .arc :=
  exact_join_y (⟨0,1/10⟩:QBox) (⟨57/100,139/200⟩:QBox) (⟨57/100,253/400⟩:QBox) (⟨253/400,139/200⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node61 join03node123

private theorem join03node125 :Region (⟨1/10,1/5⟩:QBox) (⟨57/100,139/200⟩:QBox) .base .arc :=
  exact_join_y (⟨1/10,1/5⟩:QBox) (⟨57/100,139/200⟩:QBox) (⟨57/100,253/400⟩:QBox) (⟨253/400,139/200⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch279 RecoveredArcBatch280

private theorem join03node126 :Region (⟨0,1/5⟩:QBox) (⟨57/100,139/200⟩:QBox) .base .arc :=
  exact_join_x (⟨0,1/5⟩:QBox) (⟨57/100,139/200⟩:QBox) (⟨0,1/10⟩:QBox) (⟨1/10,1/5⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node124 join03node125

private theorem join03node127 :Region (⟨1/5,3/10⟩:QBox) (⟨57/100,139/200⟩:QBox) .base .arc :=
  exact_join_y (⟨1/5,3/10⟩:QBox) (⟨57/100,139/200⟩:QBox) (⟨57/100,253/400⟩:QBox) (⟨253/400,139/200⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch281 RecoveredArcBatch282

private theorem join03node128 :Region (⟨3/10,2/5⟩:QBox) (⟨57/100,139/200⟩:QBox) .base .arc :=
  exact_join_y (⟨3/10,2/5⟩:QBox) (⟨57/100,139/200⟩:QBox) (⟨57/100,253/400⟩:QBox) (⟨253/400,139/200⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch283 RecoveredArcBatch284

private theorem join03node129 :Region (⟨1/5,2/5⟩:QBox) (⟨57/100,139/200⟩:QBox) .base .arc :=
  exact_join_x (⟨1/5,2/5⟩:QBox) (⟨57/100,139/200⟩:QBox) (⟨1/5,3/10⟩:QBox) (⟨3/10,2/5⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node127 join03node128

private theorem join03node130 :Region (⟨0,2/5⟩:QBox) (⟨57/100,139/200⟩:QBox) .base .arc :=
  exact_join_x (⟨0,2/5⟩:QBox) (⟨57/100,139/200⟩:QBox) (⟨0,1/5⟩:QBox) (⟨1/5,2/5⟩:QBox) .base .arc (by decide +kernel) (by decide +kernel) join03node126 join03node129

theorem RecoveredArcPiece03 :piece 0 3 :=by
  change Region (⟨0,2/5⟩:QBox) (⟨57/100,139/200⟩:QBox) .base .arc
  exact join03node130
#print axioms RecoveredArcPiece03
end FranklRecovery.ArcData
