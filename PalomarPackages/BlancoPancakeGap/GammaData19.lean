module

public import GammaFast

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def gammaArray19:Array ℕ:=#[10000000,3028123,9713060,2394547,2714029,9691922,2151962,2069631,2684274,9684522,2021850,1820941,2034915,2672508,9680587,1939528,1686692,1782785,2020061,2665717,9677928,1881825,1601186,1645815,1765437,2010920,2660817,9675789,1838290,1540767,1557916,1626229,1754151,2003937,2656646,9673809,1803427,1494692,1495187,1536127,1612799,1745061,1997681,2652595,9671756,1773960,1457238,1446686,1471046,1520382,1601410,1736506,1991324,2648220,9669418,1747669,1424906,1406484,1419844,1452618,1506310,1590157,1727424,1984182,2643061,9666537,1722793,1395189,1370802,1376320,1398098,1435212,1491693,1577664,1716806,1975462,2636508,9662728,1697612,1365892,1336712,1336277,1350202,1376290,1416144,1474678,1562431,1703346,1964006,2627583,9657331,1669998,1334537,1301269,1296043,1303994,1322183,1350940,1392748,1452929,1542278,1684963,1947839,2614516,9649065,1636625,1297504,1260527,1251220,1254353,1266505,1287262,1317828,1361086,1422602,1513372,1657807,1923139,2593693,9635113,1591062,1248075,1207546,1194585,1193623,1200878,1215451,1237796,1269505,1313686,1376073,1467848,1613708,1881434,2556581,9608106,1517554,1170371,1126444,1110188,1105648,1108730,1118184,1133975,1156928,1188825,1232883,1294928,1386264,1531832,1800033,2478311,9542811,1359757,1010751,965108,946732,939461,939023,943938,953840,969042,990488,1019945,1060505,1117742,1202521,1339035,1594387,2253871,9293390]
def gammaV19 (a b:ℕ):ℕ:=gammaArray19.getD (b*(b-1)/2+a) 0
theorem gammaRow19_0:GammaRowCheck 19 80557000 gammaV19 (0:Fin 19):=by
  decide +kernel
theorem gammaRow19_1:GammaRowCheck 19 80557000 gammaV19 (1:Fin 19):=by
  decide +kernel
theorem gammaRow19_2:GammaRowCheck 19 80557000 gammaV19 (2:Fin 19):=by
  decide +kernel
theorem gammaRow19_3:GammaRowCheck 19 80557000 gammaV19 (3:Fin 19):=by
  decide +kernel
theorem gammaRow19_4:GammaRowCheck 19 80557000 gammaV19 (4:Fin 19):=by
  decide +kernel
theorem gammaRow19_5:GammaRowCheck 19 80557000 gammaV19 (5:Fin 19):=by
  decide +kernel
theorem gammaRow19_6:GammaRowCheck 19 80557000 gammaV19 (6:Fin 19):=by
  decide +kernel
theorem gammaRow19_7:GammaRowCheck 19 80557000 gammaV19 (7:Fin 19):=by
  decide +kernel
theorem gammaRow19_8:GammaRowCheck 19 80557000 gammaV19 (8:Fin 19):=by
  decide +kernel
theorem gammaRow19_9:GammaRowCheck 19 80557000 gammaV19 (9:Fin 19):=by
  decide +kernel
theorem gammaRow19_10:GammaRowCheck 19 80557000 gammaV19 (10:Fin 19):=by
  decide +kernel
theorem gammaRow19_11:GammaRowCheck 19 80557000 gammaV19 (11:Fin 19):=by
  decide +kernel
theorem gammaRow19_12:GammaRowCheck 19 80557000 gammaV19 (12:Fin 19):=by
  decide +kernel
theorem gammaRow19_13:GammaRowCheck 19 80557000 gammaV19 (13:Fin 19):=by
  decide +kernel
theorem gammaRow19_14:GammaRowCheck 19 80557000 gammaV19 (14:Fin 19):=by
  decide +kernel
theorem gammaRow19_15:GammaRowCheck 19 80557000 gammaV19 (15:Fin 19):=by
  decide +kernel
theorem gammaRow19_16:GammaRowCheck 19 80557000 gammaV19 (16:Fin 19):=by
  decide +kernel
theorem gammaRow19_17:GammaRowCheck 19 80557000 gammaV19 (17:Fin 19):=by
  decide +kernel
theorem gammaRow19_18:GammaRowCheck 19 80557000 gammaV19 (18:Fin 19):=by
  decide +kernel
theorem gammaCert19:GammaCertificate 19 80557000 gammaV19:=by
  apply gammaRows_to_certificate
  intro a
  fin_cases a
  · exact gammaRow19_0
  · exact gammaRow19_1
  · exact gammaRow19_2
  · exact gammaRow19_3
  · exact gammaRow19_4
  · exact gammaRow19_5
  · exact gammaRow19_6
  · exact gammaRow19_7
  · exact gammaRow19_8
  · exact gammaRow19_9
  · exact gammaRow19_10
  · exact gammaRow19_11
  · exact gammaRow19_12
  · exact gammaRow19_13
  · exact gammaRow19_14
  · exact gammaRow19_15
  · exact gammaRow19_16
  · exact gammaRow19_17
  · exact gammaRow19_18
theorem gammaLower19 (v:PairState 19→ℝ):(80557000:ℝ)/100000000*pairNorm v≤ pairEnergy b5 v:=
  gamma_from_cert (by decide) _ gammaCert19 v
#print axioms gammaLower19
end Pancake
