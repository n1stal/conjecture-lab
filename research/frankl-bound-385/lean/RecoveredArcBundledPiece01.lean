import RecoveredArcExactJoin
import RecoveredArcGroup000
import RecoveredArcGroup001
import RecoveredArcGroup002
import RecoveredArcGroup003
import RecoveredArcGroup004
import RecoveredArcGroup005
import RecoveredArcGroup006
import RecoveredArcGroup007
import RecoveredArcGroup008
import RecoveredArcGroup009
import RecoveredArcGroup010
import RecoveredArcGroup011
import RecoveredArcGroup012
import RecoveredArcGroup013
import RecoveredArcGroup014
import RecoveredArcGroup015
import RecoveredArcGroup016
import RecoveredArcGroup017
import RecoveredArcGroup018
import RecoveredArcGroup019
import RecoveredArcGroup020
import RecoveredArcGroup021
import RecoveredArcGroup022
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxHeartbeats 4000000
namespace FranklRecovery.ArcData
private theorem join01node0 :Region (⟨0,1/320⟩:QBox) (⟨2/5,13/32⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨2/5,13/32⟩:QBox) (⟨2/5,129/320⟩:QBox) (⟨129/320,13/32⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch000 RecoveredArcBatch001

private theorem join01node1 :Region (⟨0,1/160⟩:QBox) (⟨2/5,13/32⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨2/5,13/32⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node0 RecoveredArcBatch002

private theorem join01node2 :Region (⟨0,1/320⟩:QBox) (⟨13/32,33/80⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨13/32,33/80⟩:QBox) (⟨13/32,131/320⟩:QBox) (⟨131/320,33/80⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch003 RecoveredArcBatch004

private theorem join01node3 :Region (⟨0,1/160⟩:QBox) (⟨13/32,33/80⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨13/32,33/80⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node2 RecoveredArcBatch005

private theorem join01node4 :Region (⟨0,1/160⟩:QBox) (⟨2/5,33/80⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨2/5,33/80⟩:QBox) (⟨2/5,13/32⟩:QBox) (⟨13/32,33/80⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node1 join01node3

private theorem join01node5 :Region (⟨0,1/80⟩:QBox) (⟨2/5,33/80⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨2/5,33/80⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node4 RecoveredArcBatch006

private theorem join01node6 :Region (⟨0,1/320⟩:QBox) (⟨33/80,67/160⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨33/80,67/160⟩:QBox) (⟨33/80,133/320⟩:QBox) (⟨133/320,67/160⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch007 RecoveredArcBatch008

private theorem join01node7 :Region (⟨0,1/160⟩:QBox) (⟨33/80,67/160⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨33/80,67/160⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node6 RecoveredArcBatch009

private theorem join01node8 :Region (⟨0,1/320⟩:QBox) (⟨67/160,17/40⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨67/160,17/40⟩:QBox) (⟨67/160,27/64⟩:QBox) (⟨27/64,17/40⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch010 RecoveredArcBatch011

private theorem join01node9 :Region (⟨0,1/160⟩:QBox) (⟨67/160,17/40⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨67/160,17/40⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node8 RecoveredArcBatch012

private theorem join01node10 :Region (⟨0,1/160⟩:QBox) (⟨33/80,17/40⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨33/80,17/40⟩:QBox) (⟨33/80,67/160⟩:QBox) (⟨67/160,17/40⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node7 join01node9

private theorem join01node11 :Region (⟨0,1/80⟩:QBox) (⟨33/80,17/40⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨33/80,17/40⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node10 RecoveredArcBatch013

private theorem join01node12 :Region (⟨0,1/80⟩:QBox) (⟨2/5,17/40⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/80⟩:QBox) (⟨2/5,17/40⟩:QBox) (⟨2/5,33/80⟩:QBox) (⟨33/80,17/40⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node5 join01node11

private theorem join01node13 :Region (⟨0,1/40⟩:QBox) (⟨2/5,17/40⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/40⟩:QBox) (⟨2/5,17/40⟩:QBox) (⟨0,1/80⟩:QBox) (⟨1/80,1/40⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node12 RecoveredArcBatch014

private theorem join01node14 :Region (⟨0,1/320⟩:QBox) (⟨17/40,69/160⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨17/40,69/160⟩:QBox) (⟨17/40,137/320⟩:QBox) (⟨137/320,69/160⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch015 RecoveredArcBatch016

private theorem join01node15 :Region (⟨0,1/160⟩:QBox) (⟨17/40,69/160⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨17/40,69/160⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node14 RecoveredArcBatch017

private theorem join01node16 :Region (⟨0,1/320⟩:QBox) (⟨69/160,7/16⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨69/160,7/16⟩:QBox) (⟨69/160,139/320⟩:QBox) (⟨139/320,7/16⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch018 RecoveredArcBatch019

private theorem join01node17 :Region (⟨0,1/160⟩:QBox) (⟨69/160,7/16⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨69/160,7/16⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node16 RecoveredArcBatch020

private theorem join01node18 :Region (⟨0,1/160⟩:QBox) (⟨17/40,7/16⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨17/40,7/16⟩:QBox) (⟨17/40,69/160⟩:QBox) (⟨69/160,7/16⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node15 join01node17

private theorem join01node19 :Region (⟨0,1/80⟩:QBox) (⟨17/40,7/16⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨17/40,7/16⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node18 RecoveredArcBatch021

private theorem join01node20 :Region (⟨0,1/320⟩:QBox) (⟨7/16,71/160⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨7/16,71/160⟩:QBox) (⟨7/16,141/320⟩:QBox) (⟨141/320,71/160⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch022 RecoveredArcBatch023

private theorem join01node21 :Region (⟨0,1/160⟩:QBox) (⟨7/16,71/160⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨7/16,71/160⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node20 RecoveredArcBatch024

private theorem join01node22 :Region (⟨0,1/320⟩:QBox) (⟨71/160,9/20⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨71/160,9/20⟩:QBox) (⟨71/160,143/320⟩:QBox) (⟨143/320,9/20⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch025 RecoveredArcBatch026

private theorem join01node23 :Region (⟨0,1/160⟩:QBox) (⟨71/160,9/20⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨71/160,9/20⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node22 RecoveredArcBatch027

private theorem join01node24 :Region (⟨0,1/160⟩:QBox) (⟨7/16,9/20⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨7/16,9/20⟩:QBox) (⟨7/16,71/160⟩:QBox) (⟨71/160,9/20⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node21 join01node23

private theorem join01node25 :Region (⟨0,1/80⟩:QBox) (⟨7/16,9/20⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨7/16,9/20⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node24 RecoveredArcBatch028

private theorem join01node26 :Region (⟨0,1/80⟩:QBox) (⟨17/40,9/20⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/80⟩:QBox) (⟨17/40,9/20⟩:QBox) (⟨17/40,7/16⟩:QBox) (⟨7/16,9/20⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node19 join01node25

private theorem join01node27 :Region (⟨0,1/40⟩:QBox) (⟨17/40,9/20⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/40⟩:QBox) (⟨17/40,9/20⟩:QBox) (⟨0,1/80⟩:QBox) (⟨1/80,1/40⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node26 RecoveredArcBatch029

private theorem join01node28 :Region (⟨0,1/40⟩:QBox) (⟨2/5,9/20⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/40⟩:QBox) (⟨2/5,9/20⟩:QBox) (⟨2/5,17/40⟩:QBox) (⟨17/40,9/20⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node13 join01node27

private theorem join01node29 :Region (⟨1/40,1/20⟩:QBox) (⟨2/5,9/20⟩:QBox) .base .linear :=
  exact_join_y (⟨1/40,1/20⟩:QBox) (⟨2/5,9/20⟩:QBox) (⟨2/5,17/40⟩:QBox) (⟨17/40,9/20⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch030 RecoveredArcBatch031

private theorem join01node30 :Region (⟨0,1/20⟩:QBox) (⟨2/5,9/20⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/20⟩:QBox) (⟨2/5,9/20⟩:QBox) (⟨0,1/40⟩:QBox) (⟨1/40,1/20⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node28 join01node29

private theorem join01node31 :Region (⟨0,1/320⟩:QBox) (⟨9/20,73/160⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨9/20,73/160⟩:QBox) (⟨9/20,29/64⟩:QBox) (⟨29/64,73/160⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch032 RecoveredArcBatch033

private theorem join01node32 :Region (⟨0,1/160⟩:QBox) (⟨9/20,73/160⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨9/20,73/160⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node31 RecoveredArcBatch034

private theorem join01node33 :Region (⟨0,1/320⟩:QBox) (⟨73/160,37/80⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨73/160,37/80⟩:QBox) (⟨73/160,147/320⟩:QBox) (⟨147/320,37/80⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch035 RecoveredArcBatch036

private theorem join01node34 :Region (⟨0,1/160⟩:QBox) (⟨73/160,37/80⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨73/160,37/80⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node33 RecoveredArcBatch037

private theorem join01node35 :Region (⟨0,1/160⟩:QBox) (⟨9/20,37/80⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨9/20,37/80⟩:QBox) (⟨9/20,73/160⟩:QBox) (⟨73/160,37/80⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node32 join01node34

private theorem join01node36 :Region (⟨0,1/80⟩:QBox) (⟨9/20,37/80⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨9/20,37/80⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node35 RecoveredArcBatch038

private theorem join01node37 :Region (⟨0,1/320⟩:QBox) (⟨37/80,15/32⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨37/80,15/32⟩:QBox) (⟨37/80,149/320⟩:QBox) (⟨149/320,15/32⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch039 RecoveredArcBatch040

private theorem join01node38 :Region (⟨0,1/160⟩:QBox) (⟨37/80,15/32⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨37/80,15/32⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node37 RecoveredArcBatch041

private theorem join01node39 :Region (⟨0,1/320⟩:QBox) (⟨15/32,19/40⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨15/32,19/40⟩:QBox) (⟨15/32,151/320⟩:QBox) (⟨151/320,19/40⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch042 RecoveredArcBatch043

private theorem join01node40 :Region (⟨0,1/160⟩:QBox) (⟨15/32,19/40⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨15/32,19/40⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node39 RecoveredArcBatch044

private theorem join01node41 :Region (⟨0,1/160⟩:QBox) (⟨37/80,19/40⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨37/80,19/40⟩:QBox) (⟨37/80,15/32⟩:QBox) (⟨15/32,19/40⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node38 join01node40

private theorem join01node42 :Region (⟨0,1/80⟩:QBox) (⟨37/80,19/40⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨37/80,19/40⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node41 RecoveredArcBatch045

private theorem join01node43 :Region (⟨0,1/80⟩:QBox) (⟨9/20,19/40⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/80⟩:QBox) (⟨9/20,19/40⟩:QBox) (⟨9/20,37/80⟩:QBox) (⟨37/80,19/40⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node36 join01node42

private theorem join01node44 :Region (⟨0,1/40⟩:QBox) (⟨9/20,19/40⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/40⟩:QBox) (⟨9/20,19/40⟩:QBox) (⟨0,1/80⟩:QBox) (⟨1/80,1/40⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node43 RecoveredArcBatch046

private theorem join01node45 :Region (⟨0,1/320⟩:QBox) (⟨19/40,77/160⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨19/40,77/160⟩:QBox) (⟨19/40,153/320⟩:QBox) (⟨153/320,77/160⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch047 RecoveredArcBatch048

private theorem join01node46 :Region (⟨0,1/160⟩:QBox) (⟨19/40,77/160⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨19/40,77/160⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node45 RecoveredArcBatch049

private theorem join01node47 :Region (⟨0,1/320⟩:QBox) (⟨77/160,39/80⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨77/160,39/80⟩:QBox) (⟨77/160,31/64⟩:QBox) (⟨31/64,39/80⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch050 RecoveredArcBatch051

private theorem join01node48 :Region (⟨0,1/160⟩:QBox) (⟨77/160,39/80⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨77/160,39/80⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node47 RecoveredArcBatch052

private theorem join01node49 :Region (⟨0,1/160⟩:QBox) (⟨19/40,39/80⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨19/40,39/80⟩:QBox) (⟨19/40,77/160⟩:QBox) (⟨77/160,39/80⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node46 join01node48

private theorem join01node50 :Region (⟨0,1/80⟩:QBox) (⟨19/40,39/80⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨19/40,39/80⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node49 RecoveredArcBatch053

private theorem join01node51 :Region (⟨0,1/320⟩:QBox) (⟨39/80,79/160⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨39/80,79/160⟩:QBox) (⟨39/80,157/320⟩:QBox) (⟨157/320,79/160⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch054 RecoveredArcBatch055

private theorem join01node52 :Region (⟨0,1/160⟩:QBox) (⟨39/80,79/160⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨39/80,79/160⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node51 RecoveredArcBatch056

private theorem join01node53 :Region (⟨0,1/320⟩:QBox) (⟨79/160,1/2⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/320⟩:QBox) (⟨79/160,1/2⟩:QBox) (⟨79/160,159/320⟩:QBox) (⟨159/320,1/2⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch057 RecoveredArcBatch058

private theorem join01node54 :Region (⟨0,1/160⟩:QBox) (⟨79/160,1/2⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/160⟩:QBox) (⟨79/160,1/2⟩:QBox) (⟨0,1/320⟩:QBox) (⟨1/320,1/160⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node53 RecoveredArcBatch059

private theorem join01node55 :Region (⟨0,1/160⟩:QBox) (⟨39/80,1/2⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/160⟩:QBox) (⟨39/80,1/2⟩:QBox) (⟨39/80,79/160⟩:QBox) (⟨79/160,1/2⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node52 join01node54

private theorem join01node56 :Region (⟨0,1/80⟩:QBox) (⟨39/80,1/2⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/80⟩:QBox) (⟨39/80,1/2⟩:QBox) (⟨0,1/160⟩:QBox) (⟨1/160,1/80⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node55 RecoveredArcBatch060

private theorem join01node57 :Region (⟨0,1/80⟩:QBox) (⟨19/40,1/2⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/80⟩:QBox) (⟨19/40,1/2⟩:QBox) (⟨19/40,39/80⟩:QBox) (⟨39/80,1/2⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node50 join01node56

private theorem join01node58 :Region (⟨0,1/40⟩:QBox) (⟨19/40,1/2⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/40⟩:QBox) (⟨19/40,1/2⟩:QBox) (⟨0,1/80⟩:QBox) (⟨1/80,1/40⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node57 RecoveredArcBatch061

private theorem join01node59 :Region (⟨0,1/40⟩:QBox) (⟨9/20,1/2⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/40⟩:QBox) (⟨9/20,1/2⟩:QBox) (⟨9/20,19/40⟩:QBox) (⟨19/40,1/2⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node44 join01node58

private theorem join01node60 :Region (⟨0,1/20⟩:QBox) (⟨9/20,1/2⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/20⟩:QBox) (⟨9/20,1/2⟩:QBox) (⟨0,1/40⟩:QBox) (⟨1/40,1/20⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node59 RecoveredArcBatch062

private theorem join01node61 :Region (⟨0,1/20⟩:QBox) (⟨2/5,1/2⟩:QBox) .base .linear :=
  exact_join_y (⟨0,1/20⟩:QBox) (⟨2/5,1/2⟩:QBox) (⟨2/5,9/20⟩:QBox) (⟨9/20,1/2⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node30 join01node60

private theorem join01node62 :Region (⟨1/20,1/10⟩:QBox) (⟨2/5,9/20⟩:QBox) .base .linear :=
  exact_join_x (⟨1/20,1/10⟩:QBox) (⟨2/5,9/20⟩:QBox) (⟨1/20,3/40⟩:QBox) (⟨3/40,1/10⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch063 RecoveredArcBatch064

private theorem join01node63 :Region (⟨1/20,1/10⟩:QBox) (⟨2/5,1/2⟩:QBox) .base .linear :=
  exact_join_y (⟨1/20,1/10⟩:QBox) (⟨2/5,1/2⟩:QBox) (⟨2/5,9/20⟩:QBox) (⟨9/20,1/2⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node62 RecoveredArcBatch065

private theorem join01node64 :Region (⟨0,1/10⟩:QBox) (⟨2/5,1/2⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/10⟩:QBox) (⟨2/5,1/2⟩:QBox) (⟨0,1/20⟩:QBox) (⟨1/20,1/10⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node61 join01node63

private theorem join01node65 :Region (⟨1/10,3/20⟩:QBox) (⟨2/5,1/2⟩:QBox) .base .linear :=
  exact_join_y (⟨1/10,3/20⟩:QBox) (⟨2/5,1/2⟩:QBox) (⟨2/5,9/20⟩:QBox) (⟨9/20,1/2⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch066 RecoveredArcBatch067

private theorem join01node66 :Region (⟨3/20,1/5⟩:QBox) (⟨2/5,1/2⟩:QBox) .base .linear :=
  exact_join_y (⟨3/20,1/5⟩:QBox) (⟨2/5,1/2⟩:QBox) (⟨2/5,9/20⟩:QBox) (⟨9/20,1/2⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch068 RecoveredArcBatch069

private theorem join01node67 :Region (⟨1/10,1/5⟩:QBox) (⟨2/5,1/2⟩:QBox) .base .linear :=
  exact_join_x (⟨1/10,1/5⟩:QBox) (⟨2/5,1/2⟩:QBox) (⟨1/10,3/20⟩:QBox) (⟨3/20,1/5⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node65 join01node66

private theorem join01node68 :Region (⟨0,1/5⟩:QBox) (⟨2/5,1/2⟩:QBox) .base .linear :=
  exact_join_x (⟨0,1/5⟩:QBox) (⟨2/5,1/2⟩:QBox) (⟨0,1/10⟩:QBox) (⟨1/10,1/5⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node64 join01node67

private theorem join01node69 :Region (⟨1/5,1/4⟩:QBox) (⟨2/5,1/2⟩:QBox) .base .linear :=
  exact_join_y (⟨1/5,1/4⟩:QBox) (⟨2/5,1/2⟩:QBox) (⟨2/5,9/20⟩:QBox) (⟨9/20,1/2⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch070 RecoveredArcBatch071

private theorem join01node70 :Region (⟨1/4,3/10⟩:QBox) (⟨2/5,9/20⟩:QBox) .base .linear :=
  exact_join_x (⟨1/4,3/10⟩:QBox) (⟨2/5,9/20⟩:QBox) (⟨1/4,11/40⟩:QBox) (⟨11/40,3/10⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch072 RecoveredArcBatch073

private theorem join01node71 :Region (⟨1/4,3/10⟩:QBox) (⟨2/5,1/2⟩:QBox) .base .linear :=
  exact_join_y (⟨1/4,3/10⟩:QBox) (⟨2/5,1/2⟩:QBox) (⟨2/5,9/20⟩:QBox) (⟨9/20,1/2⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node70 RecoveredArcBatch074

private theorem join01node72 :Region (⟨1/5,3/10⟩:QBox) (⟨2/5,1/2⟩:QBox) .base .linear :=
  exact_join_x (⟨1/5,3/10⟩:QBox) (⟨2/5,1/2⟩:QBox) (⟨1/5,1/4⟩:QBox) (⟨1/4,3/10⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node69 join01node71

private theorem join01node73 :Region (⟨3/10,7/20⟩:QBox) (⟨2/5,9/20⟩:QBox) .base .linear :=
  exact_join_x (⟨3/10,7/20⟩:QBox) (⟨2/5,9/20⟩:QBox) (⟨3/10,13/40⟩:QBox) (⟨13/40,7/20⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch075 RecoveredArcBatch076

private theorem join01node74 :Region (⟨3/10,7/20⟩:QBox) (⟨2/5,1/2⟩:QBox) .base .linear :=
  exact_join_y (⟨3/10,7/20⟩:QBox) (⟨2/5,1/2⟩:QBox) (⟨2/5,9/20⟩:QBox) (⟨9/20,1/2⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node73 RecoveredArcBatch077

private theorem join01node75 :Region (⟨7/20,3/8⟩:QBox) (⟨2/5,9/20⟩:QBox) .base .linear :=
  exact_join_y (⟨7/20,3/8⟩:QBox) (⟨2/5,9/20⟩:QBox) (⟨2/5,17/40⟩:QBox) (⟨17/40,9/20⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch078 RecoveredArcBatch079

private theorem join01node76 :Region (⟨3/8,2/5⟩:QBox) (⟨2/5,9/20⟩:QBox) .base .linear :=
  exact_join_y (⟨3/8,2/5⟩:QBox) (⟨2/5,9/20⟩:QBox) (⟨2/5,17/40⟩:QBox) (⟨17/40,9/20⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch080 RecoveredArcBatch081

private theorem join01node77 :Region (⟨7/20,2/5⟩:QBox) (⟨2/5,9/20⟩:QBox) .base .linear :=
  exact_join_x (⟨7/20,2/5⟩:QBox) (⟨2/5,9/20⟩:QBox) (⟨7/20,3/8⟩:QBox) (⟨3/8,2/5⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node75 join01node76

private theorem join01node78 :Region (⟨7/20,2/5⟩:QBox) (⟨2/5,1/2⟩:QBox) .base .linear :=
  exact_join_y (⟨7/20,2/5⟩:QBox) (⟨2/5,1/2⟩:QBox) (⟨2/5,9/20⟩:QBox) (⟨9/20,1/2⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node77 RecoveredArcBatch082

private theorem join01node79 :Region (⟨3/10,2/5⟩:QBox) (⟨2/5,1/2⟩:QBox) .base .linear :=
  exact_join_x (⟨3/10,2/5⟩:QBox) (⟨2/5,1/2⟩:QBox) (⟨3/10,7/20⟩:QBox) (⟨7/20,2/5⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node74 join01node78

private theorem join01node80 :Region (⟨1/5,2/5⟩:QBox) (⟨2/5,1/2⟩:QBox) .base .linear :=
  exact_join_x (⟨1/5,2/5⟩:QBox) (⟨2/5,1/2⟩:QBox) (⟨1/5,3/10⟩:QBox) (⟨3/10,2/5⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node72 join01node79

private theorem join01node81 :Region (⟨0,2/5⟩:QBox) (⟨2/5,1/2⟩:QBox) .base .linear :=
  exact_join_x (⟨0,2/5⟩:QBox) (⟨2/5,1/2⟩:QBox) (⟨0,1/5⟩:QBox) (⟨1/5,2/5⟩:QBox) .base .linear (by decide +kernel) (by decide +kernel) join01node68 join01node80

theorem RecoveredArcPiece01 :piece 0 1 :=by
  change Region (⟨0,2/5⟩:QBox) (⟨2/5,1/2⟩:QBox) .base .linear
  exact join01node81
#print axioms RecoveredArcPiece01
end FranklRecovery.ArcData
