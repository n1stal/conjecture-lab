module
public import FourierSpace
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.LinearAlgebra.Basis.VectorSpace
@[expose] public section
noncomputable section
open Set Submodule BigOperators Module
namespace DeterminantalKneser
variable {K G : Type*} [Field K] [IsAlgClosed K] [AddCommGroup G]
variable [Fintype G] [DecidableEq G]
set_option linter.unusedSectionVars false

/-- Translation of functions on the finite group. -/
def shift (g : G) : (G→K) →ₗ[K] (G→K) where
  toFun f x := f (g+x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem shift_apply (g : G) (f : G→K) (x : G) : shift g f x = f (g+x) := rfl
theorem shift_shift (g h : G) (f : G→K) : shift g (shift h f) = shift (g+h) f := by
  ext x; simp [add_assoc,add_left_comm]

def ShiftInvariant (U : Submodule K (G→K)) : Prop :=
  ∀ g : G, ∀ x ∈ U, shift g x ∈ U

/-- Every nonzero translation-invariant subspace contains a nonzero scalar
    multiple of an additive character. This uses only algebraic closedness. -/
theorem invariant_has_character (U : Submodule K (G→K)) (hne : U ≠ ⊥)
    (hU : ShiftInvariant U) :
    ∃ χ : AddChar G K, (fun g => χ g) ∈ U := by
  classical
  let P (d:ℕ) := ∃ W : Submodule K (G→K), W ≤ U ∧ W ≠ ⊥ ∧
    ShiftInvariant W ∧ finrank K W = d
  have hex : ∃ d, P d := ⟨finrank K U,U,le_rfl,hne,hU,rfl⟩
  obtain ⟨W,hWU,hWne,hW,hWdim⟩ := Nat.find_spec hex
  obtain ⟨f,hfW,hfne⟩ := (Submodule.ne_bot_iff _).mp hWne
  have : Nontrivial W := ⟨⟨⟨f,hfW⟩,0,by
    intro he; exact hfne (congrArg Subtype.val he)⟩⟩
  have hEig : ∀ g:G, ∃ μ:K, shift g f = μ • f := by
    intro g
    let A : Module.End K W := (shift g).restrict (hW g)
    have hE : ∃ μ:K, Module.End.HasEigenvalue A μ := by
      simp_rw [Module.End.hasEigenvalue_iff_mem_spectrum]
      exact spectrum.nonempty_of_isAlgClosed_of_finiteDimensional K A
    obtain ⟨μ,hμ⟩ := hE
    obtain ⟨u,hu,hune⟩ := (Submodule.ne_bot_iff _).mp hμ
    have heu : A u = μ • u := Module.End.mem_eigenspace_iff.mp hu
    let V := W ⊓ (LinearMap.ker (shift g - μ • LinearMap.id))
    have huV : (u:G→K) ∈ V := by
      refine ⟨u.2,?_⟩
      change ((shift (K:=K) g - μ • (LinearMap.id : (G→K) →ₗ[K] (G→K))) (u:G→K)) = 0
      have he : shift g (u:G→K) = μ • (u:G→K) := congrArg Subtype.val heu
      simp [he]
    have hVne : V ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨u,huV,fun h => hune (Subtype.ext h)⟩
    have hV : ShiftInvariant V := by
      intro h x hx
      refine ⟨hW h x hx.1,?_⟩
      have he := LinearMap.mem_ker.mp hx.2
      have he' : shift g x = μ • x := by simpa [sub_eq_zero] using he
      change shift g (shift h x) - μ • shift h x = 0
      rw [shift_shift,add_comm g h,←shift_shift,he',map_smul,sub_self]
    have hVdim : Nat.find hex ≤ finrank K V :=
      Nat.find_min' hex ⟨V,inf_le_left.trans hWU,hVne,hV,rfl⟩
    have hVW : V = W :=
      Submodule.eq_of_le_of_finrank_le inf_le_left (by rw [hWdim]; exact hVdim)
    have hfV : f ∈ V := hVW ▸ hfW
    have H := LinearMap.mem_ker.mp hfV.2
    exact ⟨μ,by simpa [sub_eq_zero] using H⟩
  have hf0 : f 0 ≠ 0 := by
    intro h
    apply hfne
    ext g
    obtain ⟨μ,hμ⟩ := hEig g
    have H := congrFun hμ 0
    simpa [h] using H
  let χ : AddChar G K := {
    toFun := fun g => f g / f 0
    map_zero_eq_one' := div_self hf0
    map_add_eq_mul' := by
      intro g h
      obtain ⟨μ,hμ⟩ := hEig g
      have hh := congrFun hμ h
      have h0 := congrFun hμ 0
      change f (g+h)=μ*f h at hh
      simp only [shift_apply,add_zero,Pi.smul_apply,smul_eq_mul] at h0
      rw [hh,h0]
      field_simp
    }
  refine ⟨χ,?_⟩
  have he : (fun g => χ g) = (f 0)⁻¹ • f := by
    ext g
    change f g/f 0 = (f 0)⁻¹ * f g
    rw [div_eq_mul_inv,mul_comm]
  rw [he]
  exact U.smul_mem _ (hWU hfW)

def charSpan : Submodule K (G→K) :=
  span K (range (fun χ : AddChar G K => fun g => χ g))

theorem charSpan_inv : ShiftInvariant (charSpan (K:=K) (G:=G)) := by
  intro g
  have h : charSpan (K:=K) (G:=G) ≤ (charSpan (K:=K) (G:=G)).comap (shift g) := by
    apply span_le.mpr
    rintro _ ⟨χ,rfl⟩
    change shift g (fun x => χ x) ∈ charSpan
    have he : shift g (fun x => χ x) = χ g • (fun x => χ x) := by
      ext x; simp [AddChar.map_add_eq_mul,smul_eq_mul]
    rw [he]
    exact (charSpan).smul_mem _ (subset_span (mem_range_self χ))
  exact fun x hx => h hx

/-- Elementary averaging proves that the characters span the regular
    representation, avoiding finite abelian classification. -/
theorem charSpan_top (hcard : (Fintype.card G:K) ≠ 0) :
    charSpan (K:=K) (G:=G) = ⊤ := by
  classical
  let S := charSpan (K:=K) (G:=G)
  obtain ⟨p,hp⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  let Q : (G→K) →ₗ[K] (G→K) := S.subtype.comp p
  have hQ : ∀ x∈S, Q x=x := by
    intro x hx
    have H := DFunLike.congr_fun hp (⟨x,hx⟩:S)
    exact congrArg Subtype.val H
  let A : (G→K) →ₗ[K] (G→K) :=
    (Fintype.card G:K)⁻¹ • ∑ g:G, (shift (-g)).comp (Q.comp (shift g))
  have hAform : ∀ x, A x = (Fintype.card G:K)⁻¹ • ∑ g:G, shift (-g) (Q (shift g x)) := by
    intro x
    simp [A,LinearMap.sum_apply]
  have hAin : ∀ x, A x ∈ S := by
    intro x
    rw [hAform]
    apply S.smul_mem
    apply S.sum_mem
    intro g _
    exact charSpan_inv (-g) _ (p (shift g x)).2
  have hAon : ∀ x∈S, A x=x := by
    intro x hx
    rw [hAform]
    have H : ∀ g:G, shift (-g) (Q (shift g x)) = x := by
      intro g
      rw [hQ _ (charSpan_inv g x hx),shift_shift,neg_add_cancel]
      ext a; simp
    simp_rw [H]
    simp only [Finset.sum_const,Finset.card_univ]
    rw [←Nat.cast_smul_eq_nsmul K,smul_smul,inv_mul_cancel₀ hcard,one_smul]
  have hComm : ∀ h:G, ∀ x, A (shift h x) = shift h (A x) := by
    intro h x
    rw [hAform,hAform,map_smul,map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.addRight h) _ _ ?_
    intro g
    change shift (-g) (Q (shift g (shift h x))) =
      shift h (shift (-(g+h)) (Q (shift (g+h) x)))
    simp only [shift_shift]
    have he : h + -(g+h) = -g := by abel
    rw [he]
  by_contra htop
  obtain ⟨x,hx⟩ : ∃ x:G→K,x∉S := by simpa [Submodule.eq_top_iff'] using htop
  let W := A.ker
  have hy : x-A x ∈ W := by
    rw [LinearMap.mem_ker,map_sub,hAon _ (hAin x),sub_self]
  have hyne : x-A x ≠ 0 := by
    intro he
    exact hx (sub_eq_zero.mp he ▸ hAin x)
  have hWne : W ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨x-A x,hy,hyne⟩
  have hW : ShiftInvariant W := by
    intro g y hy
    have he := LinearMap.mem_ker.mp hy
    rw [LinearMap.mem_ker,hComm,he,map_zero]
  obtain ⟨χ,hχ⟩ := invariant_has_character W hWne hW
  have hs : (fun g => χ g) ∈ S := subset_span (mem_range_self χ)
  have H := (hAon _ hs).symm.trans (LinearMap.mem_ker.mp hχ)
  have h := congrFun H 0
  simp at h

end DeterminantalKneser
