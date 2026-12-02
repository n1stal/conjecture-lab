module
public import ClarkeCircuit
public import ClarkeComposition
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
noncomputable section

def latticeCone := {z:Fin 7→ℤ // cone (fun j=>(z j:ℝ))}
abbrev FullParam := Bool×Bool×(Fin 7→ℕ)

def fullResid (side b:Bool) : Fin 7→ℤ :=
  if side then
    if b then ![2,1,1,1,1,1,4] else ![1,0,0,0,0,0,1]
  else
    if b then ![1,1,1,1,1,1,3] else 0

def fullOffset (side b:Bool) : Fin 7→ℤ :=
  if side then
    if b then ![2,1,1,1,1,1,1] else ![2,0,0,0,0,0,0]
  else
    if b then ![1,1,1,0,1,1,1] else 0

def fullPoint (p:FullParam) : Fin 7→ℤ :=
  fun j=>basisSum p.1 (fun i=>(p.2.2 i:ℤ)) j+fullResid p.1 p.2.1 j

theorem coeff_add (side:Bool) (x y:Fin 7→ℤ) :
    circuitCoeffs side (fun i=>x i+y i) =
      fun i=>circuitCoeffs side x i+circuitCoeffs side y i := by
  cases side <;> funext i <;> fin_cases i <;> simp [circuitCoeffs] <;> ring

theorem fullResid_coeff (side b:Bool) :
    circuitCoeffs side (fullResid side b)=fullOffset side b := by
  cases side <;> cases b <;> decide

theorem fullPoint_coeff (p:FullParam) :
    circuitCoeffs p.1 (fullPoint p)=fun i=>2*(p.2.2 i:ℤ)+fullOffset p.1 p.2.1 i := by
  unfold fullPoint
  rw [coeff_add,coeff_basisSum,fullResid_coeff]

theorem fullPoint_side (p:FullParam) :
    if p.1 then fullPoint p 1<fullPoint p 0 else fullPoint p 0≤fullPoint p 1 := by
  rcases p with ⟨s,b,N⟩
  cases s <;> cases b <;>
    simp [fullPoint,basisSum,basisRays,rayIndex,rays,fullResid,Fin.sum_univ_succ] <;> omega

theorem fullOffset_nonneg (s b:Bool) (i:Fin 7) : 0≤fullOffset s b i := by
  cases s <;> cases b <;> fin_cases i <;> decide

theorem fullPoint_mem (p:FullParam) :
    cone (fun j=>(fullPoint p j:ℝ)) := by
  apply (cone_partition _).mpr
  refine ⟨p.1,?_,?_⟩
  · rw [coeff_cast,fullPoint_coeff]
    intro i
    change (0:ℝ)≤((2*(p.2.2 i:ℤ)+fullOffset p.1 p.2.1 i : ℤ):ℝ)
    exact_mod_cast (show 0≤2*(p.2.2 i:ℤ)+fullOffset p.1 p.2.1 i by
      have := fullOffset_nonneg p.1 p.2.1 i
      omega)
  · have h:=fullPoint_side p
    cases hh:p.1 <;> simp only [hh,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;> exact_mod_cast h

theorem coeff_injective (s:Bool) :
    Function.Injective (circuitCoeffs (R:=ℤ) s) := by
  intro x y h
  have he := congrArg (basisSum s) h
  rw [basisSum_coeff,basisSum_coeff] at he
  funext i
  have := congrFun he i
  omega

theorem fullPoint_injective : Function.Injective fullPoint := by
  rintro ⟨s,b,N⟩ ⟨s',b',N'⟩ h
  have hs : s=s' := by
    have h1:=fullPoint_side (s,b,N)
    have h2:=fullPoint_side (s',b',N')
    rw [h] at h1
    cases s <;> cases s' <;> simp at h1 h2 ⊢ <;> omega
  subst s'
  have he : ∀i:Fin 7,2*(N i:ℤ)+fullOffset s b i=2*(N' i:ℤ)+fullOffset s b' i := by
    intro i
    have hh:=congrArg (circuitCoeffs (R:=ℤ) s) h
    rw [fullPoint_coeff (s,b,N),fullPoint_coeff (s,b',N')] at hh
    exact congrFun hh i
  have hb : b=b' := by
    cases s <;> cases b <;> cases b' <;> simp
    · have H:=he 0; simp [fullOffset] at H; omega
    · have H:=he 0; simp [fullOffset] at H; omega
    · have H:=he 1; simp [fullOffset] at H; omega
    · have H:=he 1; simp [fullOffset] at H; omega
  subst b'
  have hN : N=N' := by
    funext i
    have := he i
    omega
  subst N'
  rfl

def residueBit (z:Fin 7→ℤ) : Bool :=
  decide (((z 0+z 1+z 2+z 3+z 4+z 5+z 6)%2)=1)

theorem coeff_remainder (s:Bool) (z:Fin 7→ℤ) (i:Fin 7) :
    (circuitCoeffs s z i-fullOffset s (residueBit z) i)%2=0 := by
  cases s <;> fin_cases i <;>
    simp only [circuitCoeffs,fullOffset,residueBit,Bool.false_eq_true,ite_false,ite_true] <;>
    split_ifs <;> simp_all <;> omega

theorem coeff_lower_offset (s:Bool) (z:Fin 7→ℤ)
    (h:∀i,0≤circuitCoeffs s z i)
    (hs:if s then z 1<z 0 else z 0≤z 1) (i:Fin 7) :
    fullOffset s (residueBit z) i≤circuitCoeffs s z i := by
  have hh:=h i
  have hm:=coeff_remainder s z i
  cases s <;> fin_cases i <;> simp [fullOffset,residueBit,circuitCoeffs] at hh hs hm ⊢ <;>
    split_ifs at * <;> simp_all <;> omega

theorem fullPoint_surjective (z:latticeCone) : ∃p:FullParam,fullPoint p=z.val := by
  obtain ⟨side,hc,hs⟩:=(cone_partition _).mp z.property
  have hci : ∀i,0≤circuitCoeffs side z.val i := by
    intro i
    have h:=hc i
    rw [coeff_cast] at h
    change (0:ℝ)≤(circuitCoeffs (R:=ℤ) side z.val i:ℤ) at h
    exact_mod_cast h
  have hsi : if side then z.val 1<z.val 0 else z.val 0≤z.val 1 := by
    cases hh:side <;> simp only [hh,Bool.false_eq_true,ite_false,ite_true] at hs ⊢ <;> exact_mod_cast hs
  let b:=residueBit z.val
  let N (i:Fin 7):ℕ:=((circuitCoeffs side z.val i-fullOffset side b i)/2).toNat
  refine ⟨(side,b,N),coeff_injective side ?_⟩
  rw [show circuitCoeffs side (fullPoint (side,b,N)) =
    fun i=>2*(N i:ℤ)+fullOffset side b i from fullPoint_coeff (side,b,N)]
  funext i
  have hm:=coeff_remainder side z.val i
  have hle:=coeff_lower_offset side z.val hci hsi i
  dsimp [N,b]
  omega

def fullEquiv : FullParam ≃ latticeCone :=
  Equiv.ofBijective (fun p=>⟨fullPoint p,fullPoint_mem p⟩)
    ⟨fun _ _ h=>fullPoint_injective (congrArg Subtype.val h),
      fun z=>by obtain ⟨p,hp⟩:=fullPoint_surjective z; exact ⟨p,Subtype.ext hp⟩⟩

def fullHeight (side b:Bool):ℕ := (if side then 1 else 0)+(if b then 3 else 0)

theorem fullPoint_height (p:FullParam) :
    fullPoint p 6 = ((∑i,p.2.2 i)+fullHeight p.1 p.2.1:ℕ) := by
  rcases p with ⟨s,b,N⟩
  cases s <;> cases b <;>
    simp [fullPoint,basisSum,basisRays,rayIndex,rays,fullResid,fullHeight,Fin.sum_univ_succ]

end
end ClarkeDilates
