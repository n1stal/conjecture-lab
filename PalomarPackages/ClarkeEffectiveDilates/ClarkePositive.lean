module
public import ClarkeCoefficients
@[expose] public section
namespace ClarkeDilates
noncomputable section
set_option maxHeartbeats 4000000 in
theorem effective_even (a:ℕ):effective (2*a+2) := by
  intro r
  by_cases hr:7≤r
  · rw [dimCoeff_tail _ _ hr,traceCoeff_even_tail _ _ hr]
    norm_num
  · have hp : 0≤dimCoeff (2*a+2) r+traceCoeff (2*a+2) r := by
      interval_cases r
      · calc
          0≤(2:ℚ) := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_even_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
      · calc
          0≤(32:ℚ)+((1454:ℚ)/15)*(a:ℚ)^1+((4489:ℚ)/45)*(a:ℚ)^2+((169:ℚ)/3)*(a:ℚ)^3+((170:ℚ)/9)*(a:ℚ)^4+((56:ℚ)/15)*(a:ℚ)^5+((16:ℚ)/45)*(a:ℚ)^6 := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_even_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
            ring
      · calc
          0≤(84:ℚ)+((7231:ℚ)/15)*(a:ℚ)^1+((15236:ℚ)/15)*(a:ℚ)^2+((3055:ℚ)/3)*(a:ℚ)^3+(554:ℚ)*(a:ℚ)^4+((808:ℚ)/5)*(a:ℚ)^5+((304:ℚ)/15)*(a:ℚ)^6 := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_even_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
            ring
      · calc
          0≤(88:ℚ)+((2992:ℚ)/5)*(a:ℚ)^1+((76568:ℚ)/45)*(a:ℚ)^2+((7456:ℚ)/3)*(a:ℚ)^3+((16876:ℚ)/9)*(a:ℚ)^4+((10624:ℚ)/15)*(a:ℚ)^5+((4832:ℚ)/45)*(a:ℚ)^6 := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_even_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
            ring
      · calc
          0≤(58:ℚ)+((5306:ℚ)/15)*(a:ℚ)^1+((41738:ℚ)/45)*(a:ℚ)^2+(1376:ℚ)*(a:ℚ)^3+((11116:ℚ)/9)*(a:ℚ)^4+((8704:ℚ)/15)*(a:ℚ)^5+((4832:ℚ)/45)*(a:ℚ)^6 := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_even_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
            ring
      · calc
          0≤(8:ℚ)+((262:ℚ)/5)*(a:ℚ)^1+((2141:ℚ)/15)*(a:ℚ)^2+(197:ℚ)*(a:ℚ)^3+(154:ℚ)*(a:ℚ)^4+((408:ℚ)/5)*(a:ℚ)^5+((304:ℚ)/15)*(a:ℚ)^6 := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_even_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
            ring
      · calc
          0≤((7:ℚ)/15)*(a:ℚ)^1+((34:ℚ)/45)*(a:ℚ)^2+(3:ℚ)*(a:ℚ)^3+((26:ℚ)/9)*(a:ℚ)^4+((8:ℚ)/15)*(a:ℚ)^5+((16:ℚ)/45)*(a:ℚ)^6 := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_even_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
            ring
    have hm : 0≤dimCoeff (2*a+2) r-traceCoeff (2*a+2) r := by
      interval_cases r
      · calc
          0≤(0:ℚ) := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_even_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
      · calc
          0≤(24:ℚ)+((423:ℚ)/5)*(a:ℚ)^1+((4264:ℚ)/45)*(a:ℚ)^2+((167:ℚ)/3)*(a:ℚ)^3+((170:ℚ)/9)*(a:ℚ)^4+((56:ℚ)/15)*(a:ℚ)^5+((16:ℚ)/45)*(a:ℚ)^6 := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_even_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
            ring
      · calc
          0≤(72:ℚ)+((6686:ℚ)/15)*(a:ℚ)^1+((14891:ℚ)/15)*(a:ℚ)^2+((3041:ℚ)/3)*(a:ℚ)^3+(554:ℚ)*(a:ℚ)^4+((808:ℚ)/5)*(a:ℚ)^5+((304:ℚ)/15)*(a:ℚ)^6 := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_even_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
            ring
      · calc
          0≤(80:ℚ)+((8446:ℚ)/15)*(a:ℚ)^1+((74858:ℚ)/45)*(a:ℚ)^2+((7424:ℚ)/3)*(a:ℚ)^3+((16876:ℚ)/9)*(a:ℚ)^4+((10624:ℚ)/15)*(a:ℚ)^5+((4832:ℚ)/45)*(a:ℚ)^6 := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_even_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
            ring
      · calc
          0≤(56:ℚ)+((1712:ℚ)/5)*(a:ℚ)^1+((40568:ℚ)/45)*(a:ℚ)^2+((4096:ℚ)/3)*(a:ℚ)^3+((11116:ℚ)/9)*(a:ℚ)^4+((8704:ℚ)/15)*(a:ℚ)^5+((4832:ℚ)/45)*(a:ℚ)^6 := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_even_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
            ring
      · calc
          0≤(8:ℚ)+((781:ℚ)/15)*(a:ℚ)^1+((2066:ℚ)/15)*(a:ℚ)^2+((577:ℚ)/3)*(a:ℚ)^3+(154:ℚ)*(a:ℚ)^4+((408:ℚ)/5)*(a:ℚ)^5+((304:ℚ)/15)*(a:ℚ)^6 := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_even_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
            ring
      · calc
          0≤((2:ℚ)/15)*(a:ℚ)^1+((79:ℚ)/45)*(a:ℚ)^2+((7:ℚ)/3)*(a:ℚ)^3+((26:ℚ)/9)*(a:ℚ)^4+((8:ℚ)/15)*(a:ℚ)^5+((16:ℚ)/45)*(a:ℚ)^6 := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_even_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
            ring
    constructor <;> linarith

set_option maxHeartbeats 4000000 in
theorem effective_odd (a:ℕ):effective (2*a+3) := by
  intro r
  by_cases hr:7≤r
  · rw [dimCoeff_tail _ _ hr,traceCoeff_odd_tail _ _ hr]
    norm_num
  · have hp : 0≤dimCoeff (2*a+3) r+traceCoeff (2*a+3) r := by
      interval_cases r
      · calc
          0≤(2:ℚ) := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_odd_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
      · calc
          0≤(106:ℚ)+((3643:ℚ)/15)*(a:ℚ)^1+((9724:ℚ)/45)*(a:ℚ)^2+((313:ℚ)/3)*(a:ℚ)^3+((266:ℚ)/9)*(a:ℚ)^4+((24:ℚ)/5)*(a:ℚ)^5+((16:ℚ)/45)*(a:ℚ)^6 := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_odd_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
            ring
      · calc
          0≤(754:ℚ)+((12998:ℚ)/5)*(a:ℚ)^1+((53951:ℚ)/15)*(a:ℚ)^2+(2581:ℚ)*(a:ℚ)^3+(1034:ℚ)*(a:ℚ)^4+((1112:ℚ)/5)*(a:ℚ)^5+((304:ℚ)/15)*(a:ℚ)^6 := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_odd_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
            ring
      · calc
          0≤(1246:ℚ)+((79739:ℚ)/15)*(a:ℚ)^1+((414863:ℚ)/45)*(a:ℚ)^2+((24824:ℚ)/3)*(a:ℚ)^3+((36436:ℚ)/9)*(a:ℚ)^4+((5152:ℚ)/5)*(a:ℚ)^5+((4832:ℚ)/45)*(a:ℚ)^6 := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_odd_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
            ring
      · calc
          0≤(754:ℚ)+((47389:ℚ)/15)*(a:ℚ)^1+((255563:ℚ)/45)*(a:ℚ)^2+((16696:ℚ)/3)*(a:ℚ)^3+((27796:ℚ)/9)*(a:ℚ)^4+((4512:ℚ)/5)*(a:ℚ)^5+((4832:ℚ)/45)*(a:ℚ)^6 := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_odd_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
            ring
      · calc
          0≤(106:ℚ)+((6704:ℚ)/15)*(a:ℚ)^1+((11831:ℚ)/15)*(a:ℚ)^2+((2279:ℚ)/3)*(a:ℚ)^3+(434:ℚ)*(a:ℚ)^4+((712:ℚ)/5)*(a:ℚ)^5+((304:ℚ)/15)*(a:ℚ)^6 := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_odd_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
            ring
      · calc
          0≤(2:ℚ)+((37:ℚ)/5)*(a:ℚ)^1+((544:ℚ)/45)*(a:ℚ)^2+(11:ℚ)*(a:ℚ)^3+((50:ℚ)/9)*(a:ℚ)^4+((8:ℚ)/5)*(a:ℚ)^5+((16:ℚ)/45)*(a:ℚ)^6 := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_odd_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
            ring
    have hm : 0≤dimCoeff (2*a+3) r-traceCoeff (2*a+3) r := by
      interval_cases r
      · calc
          0≤(0:ℚ) := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_odd_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
      · calc
          0≤(106:ℚ)+((3578:ℚ)/15)*(a:ℚ)^1+((9589:ℚ)/45)*(a:ℚ)^2+((311:ℚ)/3)*(a:ℚ)^3+((266:ℚ)/9)*(a:ℚ)^4+((24:ℚ)/5)*(a:ℚ)^5+((16:ℚ)/45)*(a:ℚ)^6 := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_odd_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
            ring
      · calc
          0≤(702:ℚ)+((37849:ℚ)/15)*(a:ℚ)^1+((53456:ℚ)/15)*(a:ℚ)^2+((7729:ℚ)/3)*(a:ℚ)^3+(1034:ℚ)*(a:ℚ)^4+((1112:ℚ)/5)*(a:ℚ)^5+((304:ℚ)/15)*(a:ℚ)^6 := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_odd_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
            ring
      · calc
          0≤(1246:ℚ)+((26443:ℚ)/5)*(a:ℚ)^1+((413243:ℚ)/45)*(a:ℚ)^2+(8264:ℚ)*(a:ℚ)^3+((36436:ℚ)/9)*(a:ℚ)^4+((5152:ℚ)/5)*(a:ℚ)^5+((4832:ℚ)/45)*(a:ℚ)^6 := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_odd_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
            ring
      · calc
          0≤(702:ℚ)+((45899:ℚ)/15)*(a:ℚ)^1+((252863:ℚ)/45)*(a:ℚ)^2+((16664:ℚ)/3)*(a:ℚ)^3+((27796:ℚ)/9)*(a:ℚ)^4+((4512:ℚ)/5)*(a:ℚ)^5+((4832:ℚ)/45)*(a:ℚ)^6 := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_odd_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
            ring
      · calc
          0≤(106:ℚ)+((2213:ℚ)/5)*(a:ℚ)^1+((11696:ℚ)/15)*(a:ℚ)^2+(755:ℚ)*(a:ℚ)^3+(434:ℚ)*(a:ℚ)^4+((712:ℚ)/5)*(a:ℚ)^5+((304:ℚ)/15)*(a:ℚ)^6 := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_odd_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
            ring
      · calc
          0≤((46:ℚ)/15)*(a:ℚ)^1+((409:ℚ)/45)*(a:ℚ)^2+((31:ℚ)/3)*(a:ℚ)^3+((50:ℚ)/9)*(a:ℚ)^4+((8:ℚ)/5)*(a:ℚ)^5+((16:ℚ)/45)*(a:ℚ)^6 := by positivity
          _ = _ := by
            rw [dimCoeff_formula,traceCoeff_odd_formula]
            push_cast
            norm_num [dimensionFilter,traceFilter,truncated,fullPoly,evenPoly,oddPoly,bin6,bin3]
            ring
    constructor <;> linarith

theorem not_effective_one : ¬ effective 1 := by
  intro h
  have H:traceCoeff 1 2≤dimCoeff 1 2:=(h 2).2
  norm_num [traceCoeff,dimCoeff,traceFilter,dimensionFilter,truncated,actualFixedCount_eq,
    fixedCount_formula,fullCount_formula,fixedShift,shiftCount,Nat.choose] at H

theorem effective_iff_ge_two (m:ℕ)(hm:0<m):effective m↔2≤m := by
  constructor
  · intro h
    by_contra! hlt
    have h1:m=1:=by omega
    rw [h1] at h
    exact not_effective_one h
  · intro h
    by_cases he:m%2=0
    · have hm2:m=2*(m/2-1)+2:=by omega
      rw [hm2]
      exact effective_even _
    · have hm3:m=2*(m/2-1)+3:=by omega
      rw [hm3]
      exact effective_odd _

theorem clarke_odd_dilate_dichotomy_false :
    ¬effective 1 ∧ ∀a:ℕ,effective (2*a+3) :=
  ⟨not_effective_one,effective_odd⟩

#print axioms effective_iff_ge_two
#print axioms clarke_odd_dilate_dichotomy_false
end
end ClarkeDilates
