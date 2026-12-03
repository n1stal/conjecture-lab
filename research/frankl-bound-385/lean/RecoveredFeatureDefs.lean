import RecoveredPotential
import RecoveredRationalScalar
open scoped BigOperators
open Real Set
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace FranklRecovery.Features
open FranklEntropy Scalar
def anchorXRaw : Fin 39 → ℤ := ![
  0, 10, 20, 30, 40, 50, 60, 70, 80, 90,
  100, 110, 112, 114, 116, 118, 120, 122, 124, 126,
  128, 130, 132, 134, 136, 138, 139, 140, 142, 144,
  145, 146, 150, 155, 160, 170, 180, 190, 200
]
def anchorX (i:Fin 39):ℝ:=(anchorXRaw i:ℝ)/200
def anchorFRaw : Fin 39 → ℤ := ![
  0, -987019, -1448322, -1671134, -1735024, -1668816, -1548737, -1384960, -1184028, -1002470,
  -726519, -420185, -375193, -310152, -250681, -191067, -129285, -65335, -1690, 60253,
  122578, 185095, 248407, 312494, 377827, 443915, 477131, 499488, 522955, 584824,
  614850, 637242, 664668, 739907, 834684, 913088, 868680, 1079156, 0
]
def anchorF (i:Fin 39):ℝ:=(anchorFRaw i:ℝ)/10000000
def anchorKRaw : Fin 39 → ℤ := ![
  -17872383, -9590447, -7270628, -5551858, -4263243, -3707055, -3180312, -2833111, -2071423, -2227711,
  -833574, -763973, -669987, -495612, -432209, -323842, -215475, -107107, -2726, 95639,
  191529, 284761, 376374, 466409, 555628, 643356, 686520, 713554, 736556, 881615,
  848069, 872934, 886224, 954718, 1043354, 1074221, 965200, 1135954, 2103850
]
def anchorK (i:Fin 39):ℝ:=(anchorKRaw i:ℝ)/10000000
def knotXRaw : Fin 59 → ℤ := ![
  0, 5, 10, 15, 20, 25, 30, 35, 40, 45,
  50, 55, 60, 65, 70, 75, 80, 85, 90, 95,
  100, 105, 106, 108, 110, 112, 114, 115, 116, 118,
  120, 122, 124, 125, 126, 128, 130, 132, 134, 135,
  136, 138, 140, 142, 144, 145, 146, 148, 150, 155,
  160, 165, 170, 175, 180, 185, 190, 195, 200
]
def knotX (i:Fin 59):ℝ:=(knotXRaw i:ℝ)/200
def knotFRaw : Fin 59 → ℤ := ![
  0, 250000, 500000, 750000, 1000000, 1250000, 1500000, 1750000, 2000000, 2250000,
  2500000, 2750000, 3000000, 3250000, 3500000, 3750000, 4000000, 4250000, 4500000, 4750000,
  5000000, 4750000, 4700000, 4600000, 4500000, 4400000, 4300000, 4250000, 4200000, 4100000,
  3899451, 3676871, 3454292, 3343003, 3231713, 3009134, 2786554, 2563975, 2341396, 2230106,
  2118817, 1896237, 1673658, 1451079, 1228500, 1117210, 1005920, 783341, 560762, 4314,
  0, 0, 0, 0, 0, 0, 0, 0, 0
]
def knotF (i:Fin 59):ℝ:=(knotFRaw i:ℝ)/10000000
def knotTRaw : Fin 59 → ℤ := ![
  0, 1177160, 2131072, 2982790, 3760858, 4479088, 5145532, 5765302, 6317854, 6778781,
  7201434, 7588823, 7943373, 8267066, 8561542, 8828169, 9068095, 9282289, 9471564, 9636605,
  9777985, 9878114, 9893934, 9921624, 9944697, 9962814, 9977114, 9983000, 9987682, 9994930,
  9997902, 9999232, 9999800, 9999918, 9999974, 9999999, 9999999, 9999974, 9999800, 9999585,
  9999232, 9997902, 9995317, 9990862, 9983791, 9979008, 9973232, 9958172, 9937455, 9851820,
  9709187, 9506316, 9230503, 8863183, 8375389, 7717401, 6789847, 5326687, 0
]
def knotT (i:Fin 59):ℝ:=(knotTRaw i:ℝ)/10000000
def anchorSlot : Fin 200 → Fin 38 := ![
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
  7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  9, 9, 9, 9, 9, 9, 9, 9, 9, 9,
  10, 10, 10, 10, 10, 10, 10, 10, 10, 10,
  11, 11, 12, 12, 13, 13, 14, 14, 15, 15,
  16, 16, 17, 17, 18, 18, 19, 19, 20, 20,
  21, 21, 22, 22, 23, 23, 24, 24, 25, 26,
  27, 27, 28, 28, 29, 30, 31, 31, 31, 31,
  32, 32, 32, 32, 32, 33, 33, 33, 33, 33,
  34, 34, 34, 34, 34, 34, 34, 34, 34, 34,
  35, 35, 35, 35, 35, 35, 35, 35, 35, 35,
  36, 36, 36, 36, 36, 36, 36, 36, 36, 36,
  37, 37, 37, 37, 37, 37, 37, 37, 37, 37
]
def knotSlot : Fin 200 → Fin 58 := ![
  0, 0, 0, 0, 0, 1, 1, 1, 1, 1,
  2, 2, 2, 2, 2, 3, 3, 3, 3, 3,
  4, 4, 4, 4, 4, 5, 5, 5, 5, 5,
  6, 6, 6, 6, 6, 7, 7, 7, 7, 7,
  8, 8, 8, 8, 8, 9, 9, 9, 9, 9,
  10, 10, 10, 10, 10, 11, 11, 11, 11, 11,
  12, 12, 12, 12, 12, 13, 13, 13, 13, 13,
  14, 14, 14, 14, 14, 15, 15, 15, 15, 15,
  16, 16, 16, 16, 16, 17, 17, 17, 17, 17,
  18, 18, 18, 18, 18, 19, 19, 19, 19, 19,
  20, 20, 20, 20, 20, 21, 22, 22, 23, 23,
  24, 24, 25, 25, 26, 27, 28, 28, 29, 29,
  30, 30, 31, 31, 32, 33, 34, 34, 35, 35,
  36, 36, 37, 37, 38, 39, 40, 40, 41, 41,
  42, 42, 43, 43, 44, 45, 46, 46, 47, 47,
  48, 48, 48, 48, 48, 49, 49, 49, 49, 49,
  50, 50, 50, 50, 50, 51, 51, 51, 51, 51,
  52, 52, 52, 52, 52, 53, 53, 53, 53, 53,
  54, 54, 54, 54, 54, 55, 55, 55, 55, 55,
  56, 56, 56, 56, 56, 57, 57, 57, 57, 57
]

/-- The tie at the right endpoint .695 uses the arc branch. -/
def cell (x:ℝ):Fin 200:=⟨if x=139/200 then 138 else min 199 (⌊200*x⌋₊), by
  split
  · decide
  · exact lt_of_le_of_lt (min_le_left _ _) (by decide)⟩

theorem cell_bounds {x:ℝ}(hx0:0≤x)(hx1:x≤1):
    (cell x).val/200≤x ∧ x≤((cell x).val+1:ℕ)/200:=by
  unfold cell
  dsimp only
  split
  · rename_i h
    norm_num [h]
  · by_cases h:⌊200*x⌋₊≤199
    · rw [min_eq_right h]
      have hL:=Nat.floor_le (show 0≤200*x by positivity)
      have hU:=Nat.lt_floor_add_one (200*x)
      constructor
      · linarith only [hL]
      · push_cast
        linarith only [hU]
    · rw [min_eq_left (by omega)]
      have hL:=Nat.floor_le (show 0≤200*x by positivity)
      have hN:(199:ℝ)≤⌊200*x⌋₊:=by exact_mod_cast (show 199≤⌊200*x⌋₊ by omega)
      constructor <;> push_cast <;> linarith

theorem anchorSlotCheck : ∀j:Fin 200,
    anchorXRaw (anchorSlot j).castSucc≤(j.val:ℤ) ∧
    (j.val:ℤ)+1≤anchorXRaw (anchorSlot j).succ ∧
    anchorXRaw (anchorSlot j).castSucc<anchorXRaw (anchorSlot j).succ:=by decide +kernel

theorem knotSlotCheck : ∀j:Fin 200,
    knotXRaw (knotSlot j).castSucc≤(j.val:ℤ) ∧
    (j.val:ℤ)+1≤knotXRaw (knotSlot j).succ ∧
    knotXRaw (knotSlot j).castSucc<knotXRaw (knotSlot j).succ:=by decide +kernel

theorem anchor_bracket {x:ℝ}(hx0:0≤x)(hx1:x≤1):
    let i:=anchorSlot (cell x)
    anchorX i.castSucc≤x ∧ x≤anchorX i.succ ∧
      anchorX i.castSucc<anchorX i.succ:=by
  dsimp only
  have h:=anchorSlotCheck (cell x)
  have C:=cell_bounds hx0 hx1
  unfold anchorX
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast h.1) (by norm_num)).trans C.1,
    C.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast h.2.1) (by norm_num)),
    div_lt_div_of_pos_right (by exact_mod_cast h.2.2) (by norm_num)⟩

def anchorEarlyAt (i:Fin 38)(x:ℝ):ℝ:=
  let y:=anchorX i.castSucc
  let z:=anchorX i.succ
  let t:=(x-y)/(z-y)
  (1-t)*anchorF i.castSucc+t*anchorF i.succ+
    t*(1-t)*(z-y)*(anchorK i.castSucc-anchorK i.succ)

def early (x:ℝ):ℝ:=anchorEarlyAt (anchorSlot (cell x)) x

def lateAt (i:Fin 39)(x:ℝ):ℝ:=
  (anchorX i-m)*binEntropy x-anchorF i-anchorK i*(x-anchorX i)

def late (x:ℝ):ℝ:=
  Finset.univ.inf' Finset.univ_nonempty (fun i:Fin 39=>lateAt i x)

theorem late_le (x:ℝ)(i:Fin 39):late x≤lateAt i x:=
  Finset.inf'_le _ (Finset.mem_univ i)

def knotInterp (values:Fin 59→ℝ)(i:Fin 58)(x:ℝ):ℝ:=
  let t:=(x-knotX i.castSucc)/(knotX i.succ-knotX i.castSucc)
  (1-t)*values i.castSucc+t*values i.succ

def T (x:ℝ):ℝ:=knotInterp knotT (knotSlot (cell x)) x

def fT (x:ℝ):ℝ:=knotInterp knotF (knotSlot (cell x)) x

theorem early_late_offer {U:Type}[Fintype U](R:Law U)(X:U→ℝ)
    (hx0:∀a,0≤X a)(hx1:∀a,X a≤1):
    early (∑a,R.mass a*X a)+(∑a,R.mass a*late (X a))≤
      ((∑a,R.mass a*X a)-m)*(∑a,R.mass a*binEntropy (X a)):=by
  let a:=∑j,R.mass j*X j
  have a0:0≤a:=Finset.sum_nonneg (fun j _=>mul_nonneg (R.nonneg j) (hx0 j))
  have a1:a≤1:=by
    unfold a
    rw [←R.total]
    exact Finset.sum_le_sum (fun i _=>by nlinarith only [R.nonneg i,hx1 i])
  let i:=anchorSlot (cell a)
  let y:=anchorX i.castSucc
  let z:=anchorX i.succ
  have ⟨hy,hz,hyz⟩:=anchor_bracket a0 a1
  change y≤a at hy
  change a≤z at hz
  change y<z at hyz
  let t:=(a-y)/(z-y)
  have t0:0≤t:=div_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hyz.le)
  have t1:t≤1:=(div_le_one (sub_pos.mpr hyz)).mpr (sub_le_sub_right hz y)
  have ht:a=(1-t)*y+t*z:=by
    dsimp [t]
    field_simp
    ring
  exact adjacent_anchor_offer R X m y z (anchorF i.castSucc) (anchorF i.succ)
    (anchorK i.castSucc) (anchorK i.succ) a rfl t t0 t1 ht late
    (fun j=>late_le _ i.castSucc) (fun j=>late_le _ i.succ)

#print axioms early_late_offer
end FranklRecovery.Features
