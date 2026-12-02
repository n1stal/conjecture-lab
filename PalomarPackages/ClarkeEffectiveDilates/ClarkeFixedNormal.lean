module
public import ClarkeFixed
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
noncomputable section

def fixedLatticeCone := {z:Fin 4→ℤ // fixedCone (fun j=>(z j:ℝ))}
abbrev FixedParam := Fin 4×(Fin 4→ℕ)

def fixedResid (a:Fin 4):Fin 4→ℤ :=
  ![![0,0,0,0],![1,1,1,3],![1,1,0,2],![2,2,1,5]] a

def fixedOffset (a:Fin 4):Fin 4→ℤ :=
  ![![0,0,0,0],![1,2,1,2],![2,0,2,0],![3,2,3,2]] a

def fixedPoint (p:FixedParam):Fin 4→ℤ :=
  fun j=>fixedSum (fun i=>(p.2 i:ℤ)) j+fixedResid p.1 j

theorem fixedCoeff_add (x y:Fin 4→ℤ):
    fixedCoeffs (fun i=>x i+y i)=fun i=>fixedCoeffs x i+fixedCoeffs y i := by
  funext i
  fin_cases i <;> simp [fixedCoeffs] <;> ring

theorem fixedResid_coeff (a:Fin 4):
    fixedCoeffs (fixedResid a)=fixedOffset a := by
  fin_cases a <;> decide

theorem fixedPoint_coeff (p:FixedParam):
    fixedCoeffs (fixedPoint p)=fun i=>4*(p.2 i:ℤ)+fixedOffset p.1 i := by
  unfold fixedPoint
  rw [fixedCoeff_add,fixedCoeff_sum,fixedResid_coeff]

theorem fixedOffset_nonneg (a:Fin 4)(i:Fin 4):0≤fixedOffset a i := by
  fin_cases a <;> fin_cases i <;> decide

theorem fixedOffset_lt (a:Fin 4)(i:Fin 4):fixedOffset a i<4 := by
  fin_cases a <;> fin_cases i <;> decide

theorem fixedPoint_mem (p:FixedParam):
    fixedCone (fun j=>(fixedPoint p j:ℝ)) := by
  rw [fixedCone_iff_coeff,fixedCoeff_cast,fixedPoint_coeff]
  intro i
  change (0:ℝ)≤((4*(p.2 i:ℤ)+fixedOffset p.1 i:ℤ):ℝ)
  exact_mod_cast (show 0≤4*(p.2 i:ℤ)+fixedOffset p.1 i by
    have := fixedOffset_nonneg p.1 i; omega)

theorem fixedCoeff_injective : Function.Injective (fixedCoeffs (R:=ℤ)) := by
  intro x y h
  have he:=congrArg fixedSum h
  rw [fixedSum_coeff,fixedSum_coeff] at he
  funext i
  have := congrFun he i
  omega

theorem fixedOffset_zero (a:Fin 4):fixedOffset a 0=(a.val:ℤ) := by
  fin_cases a <;> decide

theorem fixedPoint_injective : Function.Injective fixedPoint := by
  rintro ⟨a,N⟩ ⟨b,M⟩ h
  have H:=congrArg (fixedCoeffs (R:=ℤ)) h
  rw [fixedPoint_coeff (a,N),fixedPoint_coeff (b,M)] at H
  have h0:=congrFun H 0
  change 4*(N 0:ℤ)+fixedOffset a 0=4*(M 0:ℤ)+fixedOffset b 0 at h0
  rw [fixedOffset_zero,fixedOffset_zero] at h0
  have hab:a=b := Fin.ext (by omega)
  subst b
  have he:N=M := by
    funext i
    have h:=congrFun H i
    change 4*(N i:ℤ)+fixedOffset a i=4*(M i:ℤ)+fixedOffset a i at h
    omega
  subst M
  rfl

def fixedResIndex (z:Fin 4→ℤ):Fin 4 :=
  ⟨(fixedCoeffs z 0%4).toNat,by omega⟩

theorem fixed_remainder (z:Fin 4→ℤ)(i:Fin 4):
    (fixedCoeffs z i-fixedOffset (fixedResIndex z) i)%4=0 := by
  have hres : ((fixedResIndex z).val:ℤ)=fixedCoeffs z 0%4 := by
    change (((fixedCoeffs z 0 % 4).toNat:ℕ):ℤ)=fixedCoeffs z 0 % 4
    rw [Int.toNat_of_nonneg (by omega)]
  generalize ha:fixedResIndex z=a at hres ⊢
  fin_cases a <;> fin_cases i <;> simp [fixedCoeffs,fixedOffset] at hres ⊢ <;> omega

theorem fixedPoint_surjective (z:fixedLatticeCone) : ∃p:FixedParam,fixedPoint p=z.val := by
  have hc:∀i,0≤fixedCoeffs z.val i := by
    intro i
    have h:=(fixedCone_iff_coeff _).mp z.property i
    rw [fixedCoeff_cast] at h
    change (0:ℝ)≤(fixedCoeffs (R:=ℤ) z.val i:ℤ) at h
    exact_mod_cast h
  let a:=fixedResIndex z.val
  let N (i:Fin 4):ℕ:=((fixedCoeffs z.val i-fixedOffset a i)/4).toNat
  refine ⟨(a,N),fixedCoeff_injective ?_⟩
  rw [fixedPoint_coeff (a,N)]
  funext i
  have hrem:=fixed_remainder z.val i
  have hnon:=fixedOffset_nonneg a i
  have hlt:=fixedOffset_lt a i
  have hci:=hc i
  dsimp [N]
  dsimp [a] at hnon hlt ⊢
  omega

def fixedEquiv : FixedParam ≃ fixedLatticeCone :=
  Equiv.ofBijective (fun p=>⟨fixedPoint p,fixedPoint_mem p⟩)
    ⟨fun _ _ h=>fixedPoint_injective (congrArg Subtype.val h),
      fun z=>by obtain ⟨p,hp⟩:=fixedPoint_surjective z;exact ⟨p,Subtype.ext hp⟩⟩

def fixedHeight (a:Fin 4):ℕ := ![0,3,2,5] a

theorem fixedPoint_height (p:FixedParam):
    fixedPoint p 3=(2*(∑i,p.2 i)+fixedHeight p.1:ℕ) := by
  rcases p with ⟨a,N⟩
  fin_cases a <;> simp [fixedPoint,fixedSum,fixedRays,fixedResid,fixedHeight,Fin.sum_univ_succ] <;> ring

end
end ClarkeDilates
