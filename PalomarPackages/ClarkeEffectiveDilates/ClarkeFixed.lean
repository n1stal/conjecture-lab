module
public import ClarkeCircuit
public import ClarkeComposition
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
variable {R:Type*} [CommRing R]

def fixedRays (R:Type*) [Semiring R] : Fin 4→Fin 4→R :=
  ![![1,0,0,2],![0,0,1,2],![1,2,0,2],![1,1,1,2]]

def fixedCoeffs (z:Fin 4→R) : Fin 4→R :=
  ![2*z 0-2*z 1-2*z 2+z 3,-4*z 0+2*z 3,
    -2*z 0+2*z 1-2*z 2+z 3,4*z 0+4*z 2-2*z 3]

def fixedSum (a:Fin 4→R) : Fin 4→R :=
  fun j => ∑ i:Fin 4,a i*fixedRays R i j

theorem fixedSum_coeff (z:Fin 4→R) :
    fixedSum (fixedCoeffs z)=fun j=>4*z j := by
  funext j
  fin_cases j <;> simp [fixedSum,fixedCoeffs,fixedRays,Fin.sum_univ_succ] <;> ring

theorem fixedCoeff_sum (u:Fin 4→R) :
    fixedCoeffs (fixedSum u)=fun i=>4*u i := by
  funext i
  fin_cases i <;> simp [fixedSum,fixedCoeffs,fixedRays,Fin.sum_univ_succ] <;> ring

theorem fixedCoeff_cast (z:Fin 4→ℤ) :
    fixedCoeffs (fun j=>(z j:ℝ))=fun j=>((fixedCoeffs (R:=ℤ) z j:ℤ):ℝ) := by
  funext i
  fin_cases i <;> simp [fixedCoeffs]

def fixedEmbed (z:Fin 4→R) : Fin 7→R :=
  ![z 0,z 1,z 2,z 0,z 1,z 2,z 3]

def fixedCone (z:Fin 4→ℝ) : Prop :=
  ∃ a:Fin 4→ℝ,(∀i,0≤a i) ∧ fixedSum a=z

theorem fixedCone_iff_coeff (z:Fin 4→ℝ) :
    fixedCone z ↔ ∀i,0≤fixedCoeffs z i := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    rw [fixedCoeff_sum]
    intro i
    linarith [ha i]
  · intro h
    let a (i:Fin 4):ℝ:=fixedCoeffs z i/4
    refine ⟨a,fun i=>div_nonneg (h i) (by norm_num),?_⟩
    funext j
    have hr:=congrFun (fixedSum_coeff z) j
    fin_cases j <;> simp [fixedSum,a,fixedRays,Fin.sum_univ_succ] at hr ⊢ <;> linarith

theorem actual_fixedCone (z:Fin 4→ℝ) :
    cone (fixedEmbed z) ↔ fixedCone z := by
  constructor
  · rintro ⟨a,ha,hz⟩
    let b : Fin 4→ℝ := ![(a 0+a 1)/2,(a 2+a 3)/2,(a 4+a 5)/2,(a 6+a 7)/2]
    have ha0:=ha 0;have ha1:=ha 1;have ha2:=ha 2;have ha3:=ha 3
    have ha4:=ha 4;have ha5:=ha 5;have ha6:=ha 6;have ha7:=ha 7
    refine ⟨b,?_,?_⟩
    · intro i
      fin_cases i <;> simp [b] <;> linarith
    · funext j
      have h0:=hz 0;have h1:=hz 1;have h2:=hz 2;have h3:=hz 3
      have h4:=hz 4;have h5:=hz 5;have h6:=hz 6
      simp [fixedEmbed,rays,Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6
      fin_cases j <;> simp [fixedSum,fixedRays,b,Fin.sum_univ_succ] <;> linarith
  · rintro ⟨a,ha,rfl⟩
    let b : Fin 8→ℝ:=![a 0,a 0,a 1,a 1,a 2,a 2,a 3,a 3]
    refine ⟨b,?_,?_⟩
    · intro i
      fin_cases i <;> simp [b] <;> apply ha
    · intro j
      fin_cases j <;> simp [fixedEmbed,fixedSum,fixedRays,rays,b,Fin.sum_univ_succ] <;> ring

end ClarkeDilates
