module
public import OneDimensional

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical Polynomial

theorem one_dim_height_le (P:ReflexiveHV (Fin 1)) (x:OneL) (m:ℕ) :
    P.height x≤m↔-(m:ℤ)≤x 0∧x 0≤(m:ℤ) := by
  rw [←Int.ofNat_le,P.int_height,one_dim_height,abs_le]

theorem one_dim_dilateCount (P:ReflexiveHV (Fin 1)) (m:ℕ) :
    P.dilateCount m=2*m+1 := by
  let S:Type:={x:OneL//P.height x≤m}
  let f:S→Fin (2*m+1):=fun x=>⟨(x.val 0+(m:ℤ)).toNat,by
    have hh:=(one_dim_height_le P x.val m).mp x.property
    omega⟩
  have hf:Function.Bijective f := by
    constructor
    · intro x y h
      have hx:=(one_dim_height_le P x.val m).mp x.property
      have hy:=(one_dim_height_le P y.val m).mp y.property
      have hh:=congrArg Fin.val h
      change (x.val 0+(m:ℤ)).toNat=(y.val 0+(m:ℤ)).toNat at hh
      apply Subtype.ext
      funext i
      have hi:i=0:=Subsingleton.elim _ _
      subst i
      change x.val 0=y.val 0
      omega
    · intro j
      let x:OneL:=fun _=>(j.val:ℤ)-(m:ℤ)
      have hx:P.height x≤m :=(one_dim_height_le P x m).mpr (by dsimp [x];omega)
      refine ⟨⟨x,hx⟩,?_⟩
      apply Fin.ext
      change (x 0+(m:ℤ)).toNat=j.val
      dsimp [x]
      omega
  unfold ReflexiveHV.dilateCount
  have he:=Nat.card_congr (Equiv.ofBijective f hf)
  simpa using he

theorem one_dim_ehrhartNumerator (P:ReflexiveHV (Fin 1)) :
    IsEhrhartNumerator P (1+X) := by
  intro m
  rw [Fintype.card_fin]
  have hpoly:((1-(X:ℤ[X]))^(1+1))=1-2*X+X^2 := by ring
  rw [hpoly,add_mul,sub_mul,one_mul]
  simp only [coeff_add,coeff_sub]
  have hd:=dilatePoly_coeff P m m le_rfl
  rw [hd,one_dim_dilateCount]
  have hmul:((2*X)*dilatePoly P m).coeff m =
      if m=0 then 0 else 2*(P.dilateCount (m-1):ℤ) := by
    by_cases hm:m=0
    · subst m
      rw [ite_eq_left rfl]
      change ((C (2:ℤ)*X)*dilatePoly P 0).coeff 0=0
      rw [mul_assoc,coeff_C_mul,mul_comm X,coeff_mul_X_zero,mul_zero]
    · rw [ite_eq_right hm]
      change ((C (2:ℤ)*X)*dilatePoly P m).coeff m=_
      rw [mul_assoc,coeff_C_mul,mul_comm X]
      rw [←pow_one (X:ℤ[X]),coeff_mul_X_pow',ite_eq_left (by omega : 1≤m),dilatePoly_coeff P m (m-1) (by omega)]
  rw [hmul,coeff_X_pow_mul']
  cases m with
  | zero => norm_num [Polynomial.coeff_one,Polynomial.coeff_X]
  | succ m =>
    cases m with
    | zero =>
      norm_num [Polynomial.coeff_one,Polynomial.coeff_X,one_dim_dilateCount]
    | succ m =>
      have hle:2≤m+1+1:=by omega
      rw [ite_eq_left hle]
      rw [dilatePoly_coeff P (m+1+1) (m+1+1-2) (by omega)]
      simp [Polynomial.coeff_one,Polynomial.coeff_X,one_dim_dilateCount]
      omega

theorem one_dim_moments (P:ReflexiveHV (Fin 1)) {H:ℤ[X]}
    (hH:IsEhrhartNumerator P H) :
    hMass H=2∧centeredSecondMoment H 1=1/2 := by
  have he:H=1+X:=ehrhartNumerator_unique P hH (one_dim_ehrhartNumerator P)
  rw [he]
  have hsupport:((1+X:ℤ[X])).support={0,1} := by
    ext i
    rw [Polynomial.mem_support_iff,Polynomial.coeff_add,Polynomial.coeff_one,Polynomial.coeff_X]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    by_cases h:i=0
    · simp [h]
    · by_cases h':i=1
      · simp [h']
      · simp [h,h',Ne.symm h']
  unfold hMass centeredSecondMoment
  rw [hsupport]
  constructor <;> norm_num [Polynomial.coeff_add,Polynomial.coeff_one,Polynomial.coeff_X]

#print axioms one_dim_ehrhartNumerator
#print axioms one_dim_moments
end DouaiBarycentric

