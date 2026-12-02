module
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
@[expose] public section
namespace LWWFree
open MvPolynomial Finset Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K:Type*} [Field K] [CharZero K]

abbrev S (K:Type*) [CommRing K] := MvPolynomial (Fin 4) K

def Xv (i:Fin 5):S K := Fin.cases 0 MvPolynomial.X i

def delta (i j:Fin 5):S K := Xv i-Xv j

@[simp] theorem Xv_zero : Xv (K:=K) 0=0 := rfl
@[simp] theorem Xv_succ (i:Fin 4):Xv (K:=K) i.succ=MvPolynomial.X i := rfl

def shift (a b:Fin 4)(sign:S K):S K→ₐ[K]S K :=
  MvPolynomial.aeval (fun i=>if i=a then MvPolynomial.X i + sign*MvPolynomial.X b else MvPolynomial.X i)

theorem shift_X_same (a b:Fin 4)(c:S K):shift a b c (MvPolynomial.X a)=MvPolynomial.X a+c*MvPolynomial.X b := by
  simp [shift]
theorem shift_X_other (a b i:Fin 4)(c:S K)(hi:i≠a):shift a b c (MvPolynomial.X i)=MvPolynomial.X i := by
  simp [shift,hi]

def shiftEquiv (a b:Fin 4)(h:a≠b):S K≃ₐ[K]S K :=
  AlgEquiv.ofAlgHom (shift a b 1) (shift a b (-1))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      by_cases hi:i=a
      · subst i; simp [shift,Ne.symm h]
      · simp [shift,hi])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      by_cases hi:i=a
      · subst i; simp [shift,Ne.symm h]
      · simp [shift,hi])

theorem prime_X_diff (a b:Fin 4)(h:a≠b) : Prime (MvPolynomial.X a-MvPolynomial.X b:S K) := by
  let e:=shiftEquiv (K:=K) a b h
  have he:e (MvPolynomial.X a-MvPolynomial.X b)=MvPolynomial.X a := by
    change shift a b 1 (MvPolynomial.X a-MvPolynomial.X b)=_
    rw [map_sub,shift_X_same,shift_X_other _ _ _ _ h.symm]
    ring
  apply (MulEquiv.prime_iff e).1
  rw [he]
  exact MvPolynomial.prime_X

theorem delta_prime (i j:Fin 5)(hi:i≠0)(hij:i≠j):Prime (delta (K:=K) i j) := by
  induction i using Fin.cases with
  | zero => exact False.elim (hi rfl)
  | succ a =>
    induction j using Fin.cases with
    | zero => simpa [delta] using (MvPolynomial.prime_X (R:=K) (σ:=Fin 4) (i:=a))
    | succ b =>
      exact prime_X_diff a b (fun h=>hij (congrArg Fin.succ h))

theorem delta_nonzero (i j:Fin 5)(hi:i≠0)(hij:i≠j):delta (K:=K) i j≠0 :=
  (delta_prime i j hi hij).ne_zero

theorem Xv_homogeneous (i:Fin 5):MvPolynomial.IsHomogeneous (Xv (K:=K) i) 1 := by
  induction i using Fin.cases with
  | zero => change (0:S K).IsHomogeneous 1; exact MvPolynomial.isHomogeneous_zero (Fin 4) K 1
  | succ a => exact isHomogeneous_X K a

theorem delta_homogeneous (i j:Fin 5):MvPolynomial.IsHomogeneous (delta (K:=K) i j) 1 :=
  (Xv_homogeneous i).sub (Xv_homogeneous j)

/-- A vertex labeling by scalars, with the root vertex fixed to zero. -/
def evalLabel (c:Fin 5→K) : S K→ₐ[K]K := MvPolynomial.aeval (fun a=>c a.succ)

theorem evalLabel_Xv (c:Fin 5→K)(h0:c 0=0)(i:Fin 5):
    evalLabel c (Xv (K:=K) i)=c i := by
  induction i using Fin.cases with
  | zero => simp [h0]
  | succ a => simp [evalLabel]

theorem evalLabel_delta (c:Fin 5→K)(h0:c 0=0)(i j:Fin 5):
    evalLabel c (delta (K:=K) i j)=c i-c j := by
  rw [delta,map_sub,evalLabel_Xv c h0,evalLabel_Xv c h0]

theorem delta_not_dvd (i j a b:Fin 5)(_hij:i≠j)(hab:a≠b)
    (hd:¬((a=i∧b=j)∨(a=j∧b=i))) :
    ¬delta (K:=K) i j ∣ delta a b := by
  have hchoose : ∃ c:Fin 5→K,c 0=0 ∧ c i=c j ∧ c a≠c b := by
    have h : (a≠i∧a≠j) ∨ (b≠i∧b≠j) := by
      by_cases ha:a=i∨a=j
      · by_cases hb:b=i∨b=j
        · rcases ha with ha|ha <;> rcases hb with hb|hb
          · exact False.elim (hab (ha.trans hb.symm))
          · exact False.elim (hd (Or.inl ⟨ha,hb⟩))
          · exact False.elim (hd (Or.inr ⟨ha,hb⟩))
          · exact False.elim (hab (ha.trans hb.symm))
        · exact Or.inr ⟨fun h=>hb (Or.inl h),fun h=>hb (Or.inr h)⟩
      · exact Or.inl ⟨fun h=>ha (Or.inl h),fun h=>ha (Or.inr h)⟩
    rcases h with ⟨hai,haj⟩|⟨hbi,hbj⟩
    · by_cases ha:a=0
      · refine ⟨fun v=>if v=0 then 0 else 1,by simp,?_,?_⟩
        · simp [show i≠0 by intro hi; exact hai (ha.trans hi.symm),show j≠0 by intro hj; exact haj (ha.trans hj.symm)]
        · have hb:b≠0:=fun h=>hab (ha.trans h.symm)
          simp [ha,hb]
      · refine ⟨fun v=>if v=a then 1 else 0,by simp [Ne.symm ha],?_,?_⟩
        · simp [hai.symm,haj.symm]
        · simp [hab.symm]
    · by_cases hb:b=0
      · refine ⟨fun v=>if v=0 then 0 else 1,by simp,?_,?_⟩
        · simp [show i≠0 by intro hi; exact hbi (hb.trans hi.symm),show j≠0 by intro hj; exact hbj (hb.trans hj.symm)]
        · have ha:a≠0:=fun h=>hab (h.trans hb.symm)
          simp [ha,hb]
      · refine ⟨fun v=>if v=b then 1 else 0,by simp [Ne.symm hb],?_,?_⟩
        · simp [hbi.symm,hbj.symm]
        · simp [hab]
  obtain ⟨c,hc0,hcij,hcab⟩:=hchoose
  rintro ⟨g,hg⟩
  have he := congrArg (evalLabel c) hg
  rw [map_mul,evalLabel_delta c hc0,evalLabel_delta c hc0,hcij,sub_self,zero_mul] at he
  exact hcab (sub_eq_zero.mp he)

theorem pair_product_dvd {p q f:S K}(hp:Prime p)(hnd:¬p∣q)(hpf:p∣f)(hqf:q∣f) :
    p*q∣f := by
  obtain ⟨g,rfl⟩:=hqf
  have hg:= (hp.dvd_mul.mp hpf).resolve_left hnd
  obtain ⟨x,rfl⟩:=hg
  refine ⟨x,?_⟩
  ring

end
end LWWFree
