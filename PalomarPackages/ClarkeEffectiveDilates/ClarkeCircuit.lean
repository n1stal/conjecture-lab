module
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Convex.Combination
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
variable {R:Type*} [CommRing R]

universe uR
/-- The eight homogenized vertices of Clarke Example 5.6. -/
def rays (R:Type uR) [hZ:Zero R] [hO:One R] : Fin 8→Fin 7→R :=
  ![![1,0,0,0,0,0,1],![0,0,0,1,0,0,1],
    ![0,0,1,0,0,0,1],![0,0,0,0,0,1,1],
    ![0,1,0,1,1,0,1],![1,1,0,0,1,0,1],
    ![0,0,1,1,1,0,1],![1,1,0,0,0,1,1]]

/-- The two cones remove vertices 0 and 4 respectively. -/
def rayIndex (side:Bool) : Fin 7→Fin 8 :=
  if side then ![0,1,2,3,5,6,7] else ![1,2,3,4,5,6,7]

def basisRays (R:Type*) [Zero R] [One R] (side:Bool) (i:Fin 7) :=
  rays R (rayIndex side i)

def circuitCoeffs (side:Bool) (z:Fin 7→R) : Fin 7→R :=
  if side then
    ![2*z 0-2*z 1,-z 0+z 1-z 2+z 3-z 4-z 5+z 6,
      -z 0+z 1+z 2-z 3-z 4-z 5+z 6,-z 0-z 1-z 2-z 3+z 4+z 5+z 6,
      -z 0+z 1-z 2-z 3+z 4-z 5+z 6,z 0-z 1+z 2+z 3+z 4+z 5-z 6,
      z 0+z 1+z 2+z 3-z 4+z 5-z 6]
  else
    ![z 0-z 1-z 2+z 3-z 4-z 5+z 6,-z 0+z 1+z 2-z 3-z 4-z 5+z 6,
      -z 0-z 1-z 2-z 3+z 4+z 5+z 6,-2*z 0+2*z 1,
      z 0-z 1-z 2-z 3+z 4-z 5+z 6,z 0-z 1+z 2+z 3+z 4+z 5-z 6,
      z 0+z 1+z 2+z 3-z 4+z 5-z 6]

def basisSum (side:Bool) (u:Fin 7→R) : Fin 7→R :=
  fun j => ∑ i:Fin 7,u i*basisRays R side i j

theorem basisSum_coeff (side:Bool) (z:Fin 7→R) :
    basisSum side (circuitCoeffs side z) = fun j=>2*z j := by
  cases side <;> funext j <;> fin_cases j <;>
    simp [basisSum,basisRays,rayIndex,rays,circuitCoeffs,Fin.sum_univ_succ] <;> ring

theorem coeff_basisSum (side:Bool) (u:Fin 7→R) :
    circuitCoeffs side (basisSum side u) = fun i=>2*u i := by
  cases side <;> funext j <;> fin_cases j <;>
    simp [basisSum,basisRays,rayIndex,rays,circuitCoeffs,Fin.sum_univ_succ] <;> ring

theorem coeff_cast (side:Bool) (z:Fin 7→ℤ) :
    circuitCoeffs side (fun j=>(z j:ℝ)) = fun j=>((circuitCoeffs (R:=ℤ) side z j : ℤ):ℝ) := by
  cases side <;> funext j <;> fin_cases j <;>
    simp [circuitCoeffs]

def cone (z:Fin 7→ℝ) : Prop :=
  ∃ a:Fin 8→ℝ,(∀i,0≤a i) ∧ ∀j,z j=∑ i:Fin 8,a i*rays ℝ i j

def closedCone (side:Bool) (z:Fin 7→ℝ) : Prop :=
  (∀i,0≤circuitCoeffs side z i) ∧ (if side then z 1<z 0 else z 0≤z 1)

theorem cone_partition (z:Fin 7→ℝ) :
    cone z ↔ ∃ side:Bool,closedCone side z := by
  constructor
  · rintro ⟨a,ha,hz⟩
    let s (side:Bool):Fin 7→ℝ :=
      if side then ![a 0-a 4,a 1+a 4,a 2,a 3,a 5+a 4,a 6,a 7]
      else ![a 1+a 0,a 2,a 3,a 4-a 0,a 5+a 0,a 6,a 7]
    have hs (side:Bool): basisSum side (s side)=z := by
      cases side <;> funext j <;> fin_cases j <;>
        rw [hz] <;> simp [basisSum,basisRays,rayIndex,rays,s,Fin.sum_univ_succ] <;> ring
    have hdelta : z 1-z 0=a 4-a 0 := by
      rw [hz 1,hz 0]
      simp [rays,Fin.sum_univ_succ]
    by_cases h : z 0≤z 1
    · refine ⟨false,?_,h⟩
      intro i
      rw [←hs false,coeff_basisSum]
      have hdiff : 0≤a 4-a 0 := by linarith
      have ha0:=ha 0; have ha1:=ha 1; have ha2:=ha 2; have ha3:=ha 3
      have ha4:=ha 4; have ha5:=ha 5; have ha6:=ha 6; have ha7:=ha 7
      fin_cases i <;> simp [s] <;> linarith
    · refine ⟨true,?_,by simpa using lt_of_not_ge h⟩
      intro i
      rw [←hs true,coeff_basisSum]
      have hdiff : 0≤a 0-a 4 := by linarith
      have ha0:=ha 0; have ha1:=ha 1; have ha2:=ha 2; have ha3:=ha 3
      have ha4:=ha 4; have ha5:=ha 5; have ha6:=ha 6; have ha7:=ha 7
      fin_cases i <;> simp [s] <;> linarith
  · rintro ⟨side,hc,_⟩
    let a : Fin 8→ℝ :=
      if side then ![circuitCoeffs side z 0/2,circuitCoeffs side z 1/2,
        circuitCoeffs side z 2/2,circuitCoeffs side z 3/2,0,
        circuitCoeffs side z 4/2,circuitCoeffs side z 5/2,circuitCoeffs side z 6/2]
      else ![0,circuitCoeffs side z 0/2,circuitCoeffs side z 1/2,
        circuitCoeffs side z 2/2,circuitCoeffs side z 3/2,
        circuitCoeffs side z 4/2,circuitCoeffs side z 5/2,circuitCoeffs side z 6/2]
    refine ⟨a,?_,?_⟩
    · intro i
      have hc0:=hc 0; have hc1:=hc 1; have hc2:=hc 2; have hc3:=hc 3
      have hc4:=hc 4; have hc5:=hc 5; have hc6:=hc 6
      cases side <;> fin_cases i <;> simp [a] <;> linarith
    · intro j
      have hh := congrFun (basisSum_coeff side z) j
      cases side <;> fin_cases j <;>
        simp [a,basisSum,basisRays,rayIndex,rays,Fin.sum_univ_succ] at hh ⊢ <;> linarith

end ClarkeDilates
