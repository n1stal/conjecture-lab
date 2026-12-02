module
public import PrincipalBlock
public import Mathlib.Data.Fintype.Option
@[expose] public section
namespace GammaDelta
open Matrix Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

variable {K E:Type*}[Field K][Fintype K][Fintype E][DecidableEq E]

def principalPattern (A:Matrix E E K) (r:ℕ) : Prop :=
  (∀ S:Finset E,S.card=r→(principal A S).det≠0) ∧
  (∀ S:Finset E,r<S.card→(principal A S).det=0)

theorem pattern_inj_nonsingular {I:Type*}[Fintype I][DecidableEq I]
    {A:Matrix E E K}{r:ℕ}(h:principalPattern A r)(f:I→E)(hf:Function.Injective f)
    (hc:Fintype.card I=r) : (A.submatrix f f).det≠0 := by
  obtain ⟨S,hcard,hdet⟩:=principal_det_injective_submatrix A f hf
  rw [hdet]
  exact h.1 S (hcard.trans hc)

theorem pattern_inj_singular {I:Type*}[Fintype I][DecidableEq I]
    {A:Matrix E E K}{r:ℕ}(h:principalPattern A r)(f:I→E)(hf:Function.Injective f)
    (hc:r<Fintype.card I) : (A.submatrix f f).det=0 := by
  obtain ⟨S,hcard,hdet⟩:=principal_det_injective_submatrix A f hf
  rw [hdet]
  exact h.2 S (by rw [hcard]; exact hc)

theorem kernel_vanish_two {A:Matrix E E K} {r:ℕ} (h:principalPattern A r)
    (hc:Fintype.card E=r+2) {u:E→K}(hu:A*ᵥu=0)
    {i j:E}(hij:i≠j)(hi:u i=0)(hj:u j=0):u=0 := by
  let S:Finset E:=univ\{i,j}
  have hs : S.card=r := by
    dsimp [S]
    have hh : ({i,j}:Finset E).card=2 := by simp [hij]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),card_univ,hc,hh]
    omega
  apply (principal_nonzero_iff A S).mp (h.1 S hs) u
  · intro k hk
    have he : k=i∨k=j := by
      by_cases hh:k=i
      · exact Or.inl hh
      · right
        exact (by simpa [S,hh] using hk)
    rcases he with rfl|rfl <;> assumption
  · intro k _
    exact congrFun hu k

/-- Two-dimensional kernel witnesses whose two specified coordinates form
the identity matrix force all coordinate ratios to be distinct. -/
theorem projective_ratio_bound {A:Matrix E E K}{r:ℕ}(hp:principalPattern A r)
    (hcard:Fintype.card E=r+2) (u v:E→K)(hu:A*ᵥu=0)(hv:A*ᵥv=0)
    (i₀ i₁:E)(hu0:u i₀=1)(hv0:v i₀=0)(hv1:v i₁=1) :
    Fintype.card E≤Fintype.card K+1 := by
  classical
  let f : E→Option K := fun i=>if v i=0 then none else some (u i/v i)
  have hfinj : Function.Injective f := by
    intro i j he
    by_contra hij
    by_cases hv_i:v i=0
    · by_cases hv_j:v j=0
      · have hz:=kernel_vanish_two hp hcard hv hij hv_i hv_j
        have hh := congrFun hz i₁
        simp [hv1] at hh
      · simp [f,hv_i,hv_j] at he
    · by_cases hv_j:v j=0
      · simp [f,hv_i,hv_j] at he
      · have hr : u i/v i=u j/v j := by simpa [f,hv_i,hv_j] using he
        let c:=u i/v i
        let w:E→K:=u-c•v
        have hw : A*ᵥw=0 := by
          rw [show w=u-c•v by rfl,Matrix.mulVec_sub,Matrix.mulVec_smul,hu,hv,smul_zero,sub_zero]
        have hwi : w i=0 := by
          change u i-c*v i=0
          dsimp [c]
          rw [div_mul_cancel₀ _ hv_i,sub_self]
        have hwj : w j=0 := by
          change u j-c*v j=0
          dsimp [c]
          rw [hr,div_mul_cancel₀ _ hv_j,sub_self]
        have hz:=kernel_vanish_two hp hcard hw hij hwi hwj
        have hh:=congrFun hz i₀
        change u i₀-c*v i₀=0 at hh
        simp [hu0,hv0] at hh
  simpa using Fintype.card_le_of_injective f hfinj

theorem principal_pattern_block_bound {I:Type*}[Fintype I][DecidableEq I]
    (A:Matrix (I⊕Fin 2) (I⊕Fin 2) K)(hs:signedSymmetric A)
    (hp:principalPattern A (Fintype.card I)) : Fintype.card (I⊕Fin 2)≤Fintype.card K+1 := by
  let P:Matrix I I K:=A.submatrix Sum.inl Sum.inl
  let Q:Matrix I (Fin 2) K:=A.submatrix Sum.inl Sum.inr
  let R:Matrix (Fin 2) I K:=A.submatrix Sum.inr Sum.inl
  let D:Matrix (Fin 2) (Fin 2) K:=A.submatrix Sum.inr Sum.inr
  have hA:A=Matrix.fromBlocks P Q R D := by
    ext i j
    cases i <;> cases j <;> rfl
  have hP:P.det≠0:=pattern_inj_nonsingular hp Sum.inl Sum.inl_injective rfl
  have hfull:A.det=0 := by
    have h:=pattern_inj_singular hp id Function.injective_id (by simp)
    simpa using h
  have hborder : ∀j:Fin 2, (A.submatrix (Sum.elim Sum.inl (fun _:Unit=>Sum.inr j))
      (Sum.elim Sum.inl (fun _:Unit=>Sum.inr j))).det=0 := by
    intro j
    apply pattern_inj_singular hp
    · intro a b hab
      cases a <;> cases b <;> simp_all
    · simp
  rw [hA] at hs hfull hborder
  have hSchur:=schur_zero_of_principal_pattern P Q R D hP hs hfull hborder
  obtain ⟨u,v,hu,hv,hu0,_,hv0,hv1⟩:=explicit_kernel P Q R D hP hSchur
  rw [←hA] at hu hv
  apply projective_ratio_bound hp (u:=u) (v:=v) (i₀:=Sum.inr 0) (i₁:=Sum.inr 1)
    (by simp) hu hv hu0 hv0 hv1

theorem principal_pattern_reindex {E':Type*}[Fintype E'][DecidableEq E']
    {A:Matrix E E K}{r:ℕ} (h:principalPattern A r)(e:E'≃E):
    principalPattern (A.submatrix e e) r := by
  constructor
  · intro S hcard
    exact pattern_inj_nonsingular h (e∘Subtype.val) (e.injective.comp Subtype.val_injective)
      ((Fintype.card_coe S).trans hcard)
  · intro S hcard
    exact pattern_inj_singular h (e∘Subtype.val) (e.injective.comp Subtype.val_injective)
      (by rw [Fintype.card_coe];exact hcard)

theorem signedSymmetric_reindex {E':Type*} {A:Matrix E E K}
    (hs:signedSymmetric A)(e:E'→E):signedSymmetric (A.submatrix e e) := by
  obtain ⟨σ,hσ,ht⟩:=hs
  refine ⟨σ,hσ,?_⟩
  ext i j
  exact congrFun (congrFun ht (e i)) (e j)

theorem principal_pattern_bound (A:Matrix E E K)(r:ℕ)(hc:Fintype.card E=r+2)
    (hs:signedSymmetric A)(hp:principalPattern A r):
    Fintype.card E≤Fintype.card K+1 := by
  let e:(Fin r⊕Fin 2)≃E:=Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,hc])
  have h := principal_pattern_block_bound (A.submatrix e e) (signedSymmetric_reindex hs e)
    (show principalPattern (A.submatrix e e) (Fintype.card (Fin r)) from by
      simpa using principal_pattern_reindex hp e)
  rw [← Fintype.card_congr e]
  exact h

#print axioms principal_pattern_bound
end
end GammaDelta
