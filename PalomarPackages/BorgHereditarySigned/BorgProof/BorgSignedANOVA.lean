module

public import BorgProof.BorgSignedProduct
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section

/-! Orthogonal ANOVA and exact equality filtering on finite word products.
All energies are rational; no imported spectral or signed-EKR theorem. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BorgSigned
namespace ANOVA

open Finset Product BorgCross.Frob
open scoped BigOperators

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

def size (α κ : Type*) [Fintype α] [DecidableEq α] [Fintype κ] : ℚ :=
  Fintype.card (Word α κ)

def sq (f : Word α κ → ℚ) : ℚ := dot f f

def E (f : Word α κ → ℚ) : ℚ := sq f / size α κ

def component (T : Finset α) (f : Word α κ → ℚ) : Word α κ → ℚ :=
  act (project T) f

def fibreMean (A : Finset α) (f : Word α κ → ℚ) : Word α κ → ℚ :=
  act (condition A) f

def eigen (T : Finset α) : ℚ := (-(q κ - 1)⁻¹)^T.card

def ind (U : Finset (Word α κ)) (x : Word α κ) : ℚ := if x ∈ U then 1 else 0

def density (U : Finset (Word α κ)) : ℚ := U.card / size α κ

def centered (U : Finset (Word α κ)) : Word α κ → ℚ :=
  fun x => ind U x - density U

def HammingIntersecting (U : Finset (Word α κ)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∃ i, x i = y i

lemma size_eq : size α κ = (q κ)^Fintype.card α := by
  simp [size,q,Fintype.card_fun]

lemma size_pos (hq : (2:ℚ) ≤ q κ) : 0 < size α κ := by
  rw [size_eq]
  exact pow_pos (q_pos hq) _

lemma size_nonzero (hq : (2:ℚ) ≤ q κ) : size α κ ≠ 0 :=
  ne_of_gt (size_pos hq)

lemma sq_nonneg (f : Word α κ → ℚ) : 0 ≤ sq f := by
  unfold sq dot
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma E_nonneg (hq : (2:ℚ) ≤ q κ) (f : Word α κ → ℚ) : 0 ≤ E f :=
  div_nonneg (sq_nonneg f) (size_pos hq).le

lemma sq_zero (f : Word α κ → ℚ) (h : sq f = 0) : ∀ x, f x = 0 := by
  intro x
  by_contra hx
  exact (ne_of_gt (dot_self_pos ⟨x,hx⟩)) h

lemma E_zero (hq : (2:ℚ) ≤ q κ) (f : Word α κ → ℚ)
    (h : E f = 0) : ∀ x, f x = 0 := by
  apply sq_zero f
  exact (div_eq_zero_iff.mp h).resolve_right (size_nonzero hq)

lemma act_compose {ι : Type*} [Fintype ι] (K L : Ker ι) (f : ι → ℚ) :
    act (compose K L) f = act K (act L f) := by
  funext x
  unfold act compose
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma act_scale {ι : Type*} [Fintype ι] (K : Ker ι) (a : ℚ) (f : ι → ℚ) (x : ι) :
    act (fun x y => a*K x y) f x = a * act K f x := by
  unfold act
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

lemma act_zero {ι : Type*} [Fintype ι] (f : ι → ℚ) :
    act (fun _ _ => 0) f = fun _ => 0 := by
  funext x
  simp [act]

lemma act_sum {ι ν : Type*} [Fintype ι] [DecidableEq ν]
    (K : Ker ι) (A : Finset ν) (f : ν → ι → ℚ) (x : ι) :
    act K (fun y => ∑ i ∈ A, f i y) x = ∑ i ∈ A, act K (f i) x := by
  simpa using (act_comb (L:=K) (s:=A) (fun _ : ν => (1:ℚ)) f x)

lemma act_sub {ι : Type*} [Fintype ι] (K : Ker ι) (f g : ι → ℚ) (x : ι) :
    act K (fun y => f y - g y) x = act K f x - act K g x := by
  unfold act
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  ring

lemma dot_sum_left {ι ν : Type*} [Fintype ι] (A : Finset ν)
    (f : ν → ι → ℚ) (g : ι → ℚ) :
    dot (fun x => ∑ i ∈ A, f i x) g = ∑ i ∈ A, dot (f i) g := by
  unfold dot
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

lemma dot_sum_right {ι ν : Type*} [Fintype ι] (A : Finset ν)
    (f : ι → ℚ) (g : ν → ι → ℚ) :
    dot f (fun x => ∑ i ∈ A, g i x) = ∑ i ∈ A, dot f (g i) := by
  unfold dot
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma dot_scale_right {ι : Type*} [Fintype ι] (f g : ι → ℚ) (a : ℚ) :
    dot f (fun x => a*g x) = a*dot f g := by
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma decomposition (f : Word α κ → ℚ) (x : Word α κ) :
    ∑ T : Finset α, component T f x = f x := by
  unfold component act
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul,project_partition]
  simp [delta,ite_mul]

lemma component_component (hq : (2:ℚ) ≤ q κ) (f : Word α κ → ℚ) (T S : Finset α) :
    component T (component S f) =
      if T = S then component T f else fun _ => 0 := by
  unfold component
  rw [←act_compose]
  by_cases h : T=S
  · subst S
    simp [project_same hq]
  · simp [h,project_disjoint hq _ _ h,act_zero]

lemma component_dot (hq : (2:ℚ) ≤ q κ) (f : Word α κ → ℚ) (T S : Finset α) :
    dot (component T f) (component S f) =
      if T=S then sq (component T f) else 0 := by
  by_cases h : T=S
  · simp [h,sq]
  · rw [ite_eq_right h]
    unfold component at *
    rw [symmetry_dot (project_symmetric T),←act_compose,project_disjoint hq _ _ h,act_zero]
    simp [dot]

lemma dot_component (hq : (2:ℚ) ≤ q κ) (f : Word α κ → ℚ) (T : Finset α) :
    dot f (component T f) = sq (component T f) := by
  unfold sq
  conv_rhs => unfold component
  rw [symmetry_dot (project_symmetric T),←act_compose,project_same hq]
  rfl

lemma norm_subset (hq : (2:ℚ) ≤ q κ) (f : Word α κ → ℚ)
    (D : Finset (Finset α)) :
    sq (fun x => ∑ T ∈ D, component T f x) = ∑ T ∈ D, sq (component T f) := by
  unfold sq
  rw [dot_sum_left]
  apply Finset.sum_congr rfl
  intro T hT
  rw [dot_sum_right]
  simp_rw [component_dot hq]
  rw [Finset.sum_eq_single T]
  · simp
  · intro S _ h
    simp [Ne.symm h]
  · exact fun h => (h hT).elim

lemma parseval (hq : (2:ℚ) ≤ q κ) (f : Word α κ → ℚ) :
    E f = ∑ T : Finset α, E (component T f) := by
  have h := norm_subset hq f (Finset.univ : Finset (Finset α))
  simp only [decomposition] at h
  unfold E
  rw [h,Finset.sum_div]

lemma fibre_component (hq : (2:ℚ) ≤ q κ) (f : Word α κ → ℚ) (A T : Finset α) :
    fibreMean A (component T f) =
      if T ⊆ A then component T f else fun _ => 0 := by
  unfold fibreMean component
  rw [←act_compose,condition_project hq]
  split <;> simp [act_zero]

lemma fibre_decomposition (hq : (2:ℚ) ≤ q κ) (f : Word α κ → ℚ)
    (A : Finset α) (x : Word α κ) :
    fibreMean A f x = ∑ T ∈ A.powerset, component T f x := by
  calc
    fibreMean A f x = fibreMean A (fun y => ∑ T : Finset α, component T f y) x := by
      congr 1
      funext y
      exact (decomposition f y).symm
    _ = ∑ T : Finset α, fibreMean A (component T f) x := by
      exact act_sum _ _ _ _
    _ = ∑ T ∈ A.powerset, component T f x := by
      simp_rw [fibre_component hq]
      have h : (Finset.univ.filter fun T : Finset α => T ⊆ A) = A.powerset := by
        ext T
        simp
      rw [←h,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro T _
      by_cases hT : T ⊆ A <;> simp [hT]

lemma fibre_energy (hq : (2:ℚ) ≤ q κ) (f : Word α κ → ℚ) (A : Finset α) :
    E (fibreMean A f) = ∑ T ∈ A.powerset, E (component T f) := by
  unfold E
  have he : fibreMean A f = fun x => ∑ T ∈ A.powerset, component T f x :=
    funext (fibre_decomposition hq f A)
  rw [he,norm_subset hq,Finset.sum_div]

lemma hamming_component (hq : (2:ℚ) ≤ q κ) (f : Word α κ → ℚ) (T : Finset α) :
    act hamming (component T f) = fun x => eigen (κ:=κ) T * component T f x := by
  unfold component eigen
  rw [←act_compose,hamming_project hq]
  funext x
  exact act_scale _ _ _ _

lemma hamming_energy (hq : (2:ℚ) ≤ q κ) (f : Word α κ → ℚ) :
    dot f (act hamming f) / size α κ =
      ∑ T : Finset α, eigen (κ:=κ) T * E (component T f) := by
  have h : act hamming f =
      fun x => ∑ T : Finset α, eigen (κ:=κ) T * component T f x := by
    funext x
    calc
      act hamming f x = act hamming (fun y => ∑ T : Finset α, component T f y) x := by
        congr 1
        funext y
        exact (decomposition f y).symm
      _ = ∑ T : Finset α, act hamming (component T f) x := act_sum _ _ _ _
      _ = _ := by simp_rw [hamming_component hq]
  rw [h,dot_sum_right,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro T _
  rw [dot_scale_right,dot_component hq]
  unfold E
  ring

lemma component_depends (T : Finset α) (f : Word α κ → ℚ) (x y : Word α κ)
    (h : ∀ i ∈ T, x i = y i) :
    component T f x = component T f y := by
  unfold component act
  apply Finset.sum_congr rfl
  intro z _
  rw [project_depends T x y h z]

lemma empty_kernel (x y : Word α κ) :
    project (∅:Finset α) x y = ((q κ)⁻¹)^Fintype.card α := by
  simp [project,tensor,avg]

lemma empty_component (_hq : (2:ℚ) ≤ q κ) (f : Word α κ → ℚ) (x : Word α κ) :
    component ∅ f x = (∑ y : Word α κ, f y) / size α κ := by
  unfold component act
  simp only [empty_kernel,←Finset.mul_sum,size_eq,inv_pow]
  exact (div_eq_inv_mul _ _).symm

lemma sum_ind (U : Finset (Word α κ)) : ∑ x : Word α κ, ind U x = U.card := by
  unfold ind
  rw [←Finset.sum_filter]
  simp

lemma density_pos (hq : (2:ℚ) ≤ q κ) {U : Finset (Word α κ)} (hU : U.Nonempty) :
    0 < density U := by
  unfold density
  exact div_pos (by exact_mod_cast Finset.card_pos.mpr hU) (size_pos hq)

lemma density_le_one (hq : (2:ℚ) ≤ q κ) (U : Finset (Word α κ)) :
    density U ≤ 1 := by
  unfold density
  apply (div_le_iff₀ (size_pos hq)).2
  rw [one_mul]
  unfold size
  exact_mod_cast Finset.card_le_univ U

lemma sum_centered (hq : (2:ℚ) ≤ q κ) (U : Finset (Word α κ)) :
    ∑ x : Word α κ, centered U x = 0 := by
  unfold centered density
  rw [Finset.sum_sub_distrib,sum_ind]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change (U.card:ℚ)-size α κ*((U.card:ℚ)/size α κ)=0
  field_simp [size_nonzero hq]
  ring

lemma centered_empty (hq : (2:ℚ) ≤ q κ) (U : Finset (Word α κ)) :
    component ∅ (centered U) = fun _ => 0 := by
  funext x
  rw [empty_component hq,sum_centered hq]
  simp

lemma ind_empty (hq : (2:ℚ) ≤ q κ) (U : Finset (Word α κ)) :
    component ∅ (ind U) = fun _ => density U := by
  funext x
  rw [empty_component hq,sum_ind,density]

lemma constant_component_zero (hq : (2:ℚ) ≤ q κ) (T : Finset α)
    (hT : T.Nonempty) (c : ℚ) :
    component (κ:=κ) T (fun _ => c) = fun _ => 0 := by
  have hc : component (κ:=κ) (∅:Finset α) (fun _ => c) = fun _ => c := by
    funext x
    rw [empty_component hq]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change size α κ*c/size α κ=c
    field_simp [size_nonzero hq]
  have he := component_component hq (fun _ : Word α κ => c) T ∅
  rw [hc,ite_eq_right hT.ne_empty] at he
  exact he

lemma ind_centered_component (hq : (2:ℚ) ≤ q κ) (U : Finset (Word α κ))
    (T : Finset α) (hT : T.Nonempty) :
    component T (ind U) = component T (centered U) := by
  funext x
  unfold centered component
  rw [act_sub]
  have hz := congrFun (constant_component_zero hq T hT (density U)) x
  change act (project T) (fun _ : Word α κ => density U) x = 0 at hz
  rw [hz,sub_zero]

lemma E_constant (hq : (2:ℚ) ≤ q κ) (c : ℚ) :
    E (fun _ : Word α κ => c) = c^2 := by
  unfold E sq dot
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change size α κ*(c*c)/size α κ = c^2
  field_simp [size_nonzero hq]

lemma E_ind (_hq : (2:ℚ) ≤ q κ) (U : Finset (Word α κ)) :
    E (ind U) = density U := by
  unfold E sq dot density
  congr 1
  have he (x : Word α κ) : ind U x * ind U x = ind U x := by
    by_cases h : x ∈ U <;> simp [ind,h]
  simp_rw [he]
  exact sum_ind U

lemma E_centered (hq : (2:ℚ) ≤ q κ) (U : Finset (Word α κ)) :
    E (centered U) = density U * (1-density U) := by
  have he (x : Word α κ) :
      centered U x * centered U x =
        ind U x - 2*density U*ind U x + (density U)^2 := by
    by_cases h : x∈U <;> simp [centered,ind,h] <;> ring
  unfold E sq dot
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,sum_ind]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change ((U.card:ℚ)-2*density U*(U.card:ℚ)+size α κ*density U^2)/size α κ =
    density U*(1-density U)
  unfold density
  field_simp [size_nonzero hq]
  ring

lemma centered_nonempty_parseval (hq : (2:ℚ) ≤ q κ) (U : Finset (Word α κ)) :
    ∑ T ∈ (Finset.univ.erase (∅:Finset α)), E (component T (centered U)) =
      density U * (1-density U) := by
  calc
    (∑ T ∈ (Finset.univ.erase (∅:Finset α)), E (component T (centered U))) =
        (∑ T ∈ (Finset.univ.erase (∅:Finset α)), E (component T (centered U))) +
          E (component ∅ (centered U)) := by
      rw [centered_empty hq,E_constant hq]
      norm_num
    _ = (∑ T : Finset α, E (component T (centered U))) :=
      Finset.sum_erase_add _ _ (Finset.mem_univ (∅:Finset α))
    _ = E (centered U) := (parseval hq _).symm
    _ = _ := E_centered hq U

lemma hamming_ind_zero (hq : (2:ℚ) ≤ q κ) {U : Finset (Word α κ)}
    (hU : HammingIntersecting U) : dot (ind U) (act hamming (ind U)) = 0 := by
  unfold dot act
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : x∈U
  · rw [ind,ite_eq_left hx,one_mul]
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : y∈U
    · rw [hamming_off_zero hq x y (hU x hx y hy),zero_mul]
    · simp [ind,hy]
  · simp [ind,hx]

lemma hamming_identity (hq : (2:ℚ) ≤ q κ) {U : Finset (Word α κ)}
    (hU : HammingIntersecting U) :
    density U^2 + ∑ T ∈ (Finset.univ.erase (∅:Finset α)),
      eigen (κ:=κ) T * E (component T (centered U)) = 0 := by
  have h := hamming_energy hq (ind U)
  rw [hamming_ind_zero hq hU,zero_div,
    ←Finset.sum_erase_add _ _ (Finset.mem_univ (∅:Finset α)),
    ind_empty hq,E_constant hq] at h
  have he : eigen (κ:=κ) (∅:Finset α) = 1 := by simp [eigen]
  rw [he,one_mul] at h
  have hs : (∑ T ∈ Finset.univ.erase (∅:Finset α),
      eigen (κ:=κ) T*E (component T (ind U))) =
      ∑ T ∈ Finset.univ.erase (∅:Finset α),
      eigen (κ:=κ) T*E (component T (centered U)) := by
    apply Finset.sum_congr rfl
    intro T hT
    rw [ind_centered_component hq U T
      (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hT).1)]
  rw [hs] at h
  linarith

lemma radius_pos (hq : (2:ℚ) ≤ q κ) : 0 < (q κ-1)⁻¹ :=
  inv_pos.mpr (q_more_pos hq)

lemma radius_le_one (hq : (2:ℚ) ≤ q κ) : (q κ-1)⁻¹ ≤ 1 := by
  apply inv_le_one_of_one_le₀
  linarith

lemma eigen_lower (hq : (2:ℚ) ≤ q κ) (T : Finset α) (hT : T.Nonempty) :
    -(q κ-1)⁻¹ ≤ eigen (κ:=κ) T := by
  have hp := radius_pos hq
  have hr := radius_le_one hq
  unfold eigen
  have hab : |(-(q κ-1)⁻¹)^T.card| ≤ (q κ-1)⁻¹ := by
    rw [abs_pow,abs_neg,abs_of_pos hp]
    by_cases he : (q κ-1)⁻¹=1
    · simp [he]
    · by_cases hc : T.card=1
      · simp [hc]
      · have hc' : 1<T.card := by have := Finset.card_pos.mpr hT; omega
        exact (pow_lt_self_of_lt_one₀ hp (lt_of_le_of_ne hr he) hc').le
  exact (abs_le.mp hab).1

lemma eigen_strict (hq : (2:ℚ) ≤ q κ) (T : Finset α) (hT : 1 < T.card)
    (h : 2 < q κ ∨ T.card = 2) : -(q κ-1)⁻¹ < eigen (κ:=κ) T := by
  have hp := radius_pos hq
  rcases h with hq'|hc
  · have hr : (q κ-1)⁻¹ < 1 := by
      apply inv_lt_one_of_one_lt₀
      linarith
    have hab : |(-(q κ-1)⁻¹)^T.card| < (q κ-1)⁻¹ := by
      rw [abs_pow,abs_neg,abs_of_pos hp]
      simpa using (pow_lt_pow_right_of_lt_one₀ hp hr hT :
        ((q κ-1)⁻¹)^T.card < ((q κ-1)⁻¹)^1)
    unfold eigen
    exact (abs_lt.mp hab).1
  · unfold eigen
    rw [hc]
    nlinarith

lemma hamming_density (hq : (2:ℚ) ≤ q κ) {U : Finset (Word α κ)}
    (hU : HammingIntersecting U) (hN : U.Nonempty) :
    0 < density U ∧ density U ≤ (q κ)⁻¹ := by
  have hp := density_pos hq hN
  have hR := hamming_identity hq hU
  have hP := centered_nonempty_parseval hq U
  have hsum : -(q κ-1)⁻¹*(density U*(1-density U)) ≤
      ∑ T ∈ Finset.univ.erase (∅:Finset α), eigen (κ:=κ) T*E (component T (centered U)) := by
    rw [←hP,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro T hT
    exact mul_le_mul_of_nonneg_right
      (eigen_lower hq T (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hT).1))
      (E_nonneg hq _)
  have hr : 0 < q κ-1 := q_more_pos hq
  have hh : density U^2 ≤ (q κ-1)⁻¹*(density U*(1-density U)) := by linarith
  have hx := mul_le_mul_of_nonneg_left hh hr.le
  rw [←mul_assoc,mul_inv_cancel₀ (ne_of_gt hr),one_mul] at hx
  have hy : density U * (q κ*density U-1) ≤ 0 := by nlinarith
  have hz : q κ*density U ≤ 1 := by
    by_contra h
    have := mul_pos hp (show 0<q κ*density U-1 by linarith)
    linarith
  refine ⟨hp,?_⟩
  rw [←one_div]
  apply (le_div_iff₀ (q_pos hq)).2
  simpa [mul_comm] using hz

lemma eigen_equality (hq : (2:ℚ) ≤ q κ) {U : Finset (Word α κ)}
    (hU : HammingIntersecting U) (hd : density U = (q κ)⁻¹)
    (T : Finset α) (hT : T.Nonempty) (hE : E (component T (centered U)) > 0) :
    eigen (κ:=κ) T = -(q κ-1)⁻¹ := by
  let R : Finset (Finset α) := Finset.univ.erase ∅
  have hP := centered_nonempty_parseval hq U
  have hH := hamming_identity hq hU
  have hzero : ∑ S ∈ R, (eigen (κ:=κ) S+(q κ-1)⁻¹)*E (component S (centered U)) = 0 := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib,←Finset.mul_sum]
    change (∑ S ∈ Finset.univ.erase (∅:Finset α), _) +
      (q κ-1)⁻¹*(∑ S ∈ Finset.univ.erase (∅:Finset α), _) = 0
    rw [hP,hd]
    rw [hd] at hH
    have hr : q κ-1 ≠ 0 := ne_of_gt (q_more_pos hq)
    have hp := q_nonzero hq
    have he : (q κ)⁻¹^2 = (q κ-1)⁻¹*((q κ)⁻¹*(1-(q κ)⁻¹)) := by
      field_simp
    linarith
  have hn (S : Finset α) (hS : S ∈ R) :
      0 ≤ (eigen (κ:=κ) S+(q κ-1)⁻¹)*E (component S (centered U)) := by
    have hs : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
    exact mul_nonneg (by have := eigen_lower hq S hs; linarith) (E_nonneg hq _)
  have ht : T∈R := Finset.mem_erase.mpr ⟨hT.ne_empty,Finset.mem_univ _⟩
  have he := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hzero T ht
  rcases mul_eq_zero.mp he with he|he
  · linarith
  · linarith

end ANOVA
end BorgSigned
