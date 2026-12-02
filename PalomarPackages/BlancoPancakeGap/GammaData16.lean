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
def gammaArray16:Array ℕ:=#[10000000,3798599,9705936,3083188,3468863,9678466,2799655,2738507,3429518,9668247,2644490,2446134,2691923,3412859,9662388,2544408,2284598,2394143,2670317,3402349,9657992,2472529,2179178,2227895,2368111,2655546,3393808,9653958,2416371,2102206,2117801,2197367,2348933,2642638,3385421,9649619,2368964,2040570,2035628,2082177,2173126,2330951,2629131,3375886,9644330,2325549,1986571,1967573,1993636,2051557,2148709,2310907,2612909,3363705,9637173,2281856,1934322,1904838,1916851,1954234,2018251,2119610,2285394,2591109,3346475,9626479,2232513,1877398,1839410,1840916,1864156,1907466,1975435,2080018,2249010,2558587,3319469,9608647,2168048,1805499,1760024,1753020,1765624,1794533,1841391,1912001,2018973,2190670,2504082,3271563,9574285,2065512,1695073,1642656,1628344,1632317,1650188,1681946,1730396,1801893,1909432,2081845,2397061,3170021,9491199,1840020,1464189,1406998,1387117,1384021,1392602,1411811,1442716,1488452,1555332,1656007,1818619,2119930,2873408,9174051]
def gammaV16 (a b:ℕ):ℕ:=gammaArray16.getD (b*(b-1)/2+a) 0
theorem gammaRow16_0:GammaRowCheck 16 74768000 gammaV16 (0:Fin 16):=by
  decide +kernel
theorem gammaRow16_1:GammaRowCheck 16 74768000 gammaV16 (1:Fin 16):=by
  decide +kernel
theorem gammaRow16_2:GammaRowCheck 16 74768000 gammaV16 (2:Fin 16):=by
  decide +kernel
theorem gammaRow16_3:GammaRowCheck 16 74768000 gammaV16 (3:Fin 16):=by
  decide +kernel
theorem gammaRow16_4:GammaRowCheck 16 74768000 gammaV16 (4:Fin 16):=by
  decide +kernel
theorem gammaRow16_5:GammaRowCheck 16 74768000 gammaV16 (5:Fin 16):=by
  decide +kernel
theorem gammaRow16_6:GammaRowCheck 16 74768000 gammaV16 (6:Fin 16):=by
  decide +kernel
theorem gammaRow16_7:GammaRowCheck 16 74768000 gammaV16 (7:Fin 16):=by
  decide +kernel
theorem gammaRow16_8:GammaRowCheck 16 74768000 gammaV16 (8:Fin 16):=by
  decide +kernel
theorem gammaRow16_9:GammaRowCheck 16 74768000 gammaV16 (9:Fin 16):=by
  decide +kernel
theorem gammaRow16_10:GammaRowCheck 16 74768000 gammaV16 (10:Fin 16):=by
  decide +kernel
theorem gammaRow16_11:GammaRowCheck 16 74768000 gammaV16 (11:Fin 16):=by
  decide +kernel
theorem gammaRow16_12:GammaRowCheck 16 74768000 gammaV16 (12:Fin 16):=by
  decide +kernel
theorem gammaRow16_13:GammaRowCheck 16 74768000 gammaV16 (13:Fin 16):=by
  decide +kernel
theorem gammaRow16_14:GammaRowCheck 16 74768000 gammaV16 (14:Fin 16):=by
  decide +kernel
theorem gammaRow16_15:GammaRowCheck 16 74768000 gammaV16 (15:Fin 16):=by
  decide +kernel
theorem gammaCert16:GammaCertificate 16 74768000 gammaV16:=by
  apply gammaRows_to_certificate
  intro a
  fin_cases a
  · exact gammaRow16_0
  · exact gammaRow16_1
  · exact gammaRow16_2
  · exact gammaRow16_3
  · exact gammaRow16_4
  · exact gammaRow16_5
  · exact gammaRow16_6
  · exact gammaRow16_7
  · exact gammaRow16_8
  · exact gammaRow16_9
  · exact gammaRow16_10
  · exact gammaRow16_11
  · exact gammaRow16_12
  · exact gammaRow16_13
  · exact gammaRow16_14
  · exact gammaRow16_15
theorem gammaLower16 (v:PairState 16→ℝ):(74768000:ℝ)/100000000*pairNorm v≤ pairEnergy b5 v:=
  gamma_from_cert (by decide) _ gammaCert16 v
#print axioms gammaLower16
end Pancake
