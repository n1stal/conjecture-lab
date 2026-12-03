module
public import SettingBehavior
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.FieldSimp
@[expose] public section
namespace SettingSharp
open scoped BigOperators Pointwise Classical
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {I J A B D E : Type}

/-- Actual finite-dimensional tensor-product real projective model.
The bipartite pure state is `∑d ampl d |d,d⟩`. Rows of each measurement
matrix are an orthonormal basis, grouped by the reported local label.
Real orthonormal bases and states also define complex quantum PVMs. -/
structure RealModel (I J A B D : Type) [Fintype D] where
  ampl : D → ℝ
  basisA : I → D → D → ℝ
  basisB : J → D → D → ℝ
  labelA : I → D → A
  labelB : J → D → B
  norm : (∑ d, (ampl d)^2)=1
  orthA : ∀ x i j, (∑ d,basisA x i d * basisA x j d)=if i=j then 1 else 0
  orthB : ∀ y i j, (∑ d,basisB y i d * basisB y j d)=if i=j then 1 else 0

variable [Fintype D]

def RealModel.amp (M : RealModel I J A B D) (x : I) (y : J) (i j : D) : ℝ :=
  ∑ d, M.ampl d * M.basisA x i d * M.basisB y j d

def RealModel.born (M : RealModel I J A B D) : Beh I J A B := by
  classical exact fun x y a b =>
    ∑ i:D,∑ j:D,if a=M.labelA x i ∧ b=M.labelB y j then (M.amp x y i j)^2 else 0

/-- This existential uses actual tensor-product amplitudes and normalized
projective measurements, with no correlation relaxation. -/
def RealQuantum (p : Beh I J A B) : Prop :=
  ∃ (D : Type) (fin : Fintype D) (M : @RealModel I J A B D fin),
    @RealModel.born I J A B D fin M = p

theorem quantum_model (M : RealModel I J A B D) : RealQuantum M.born :=
  ⟨D,inferInstance,M,rfl⟩

def identityBasis (i j : D) : ℝ := by classical exact if i=j then 1 else 0

theorem identity_orth (i j : D) : (∑ d,identityBasis i d * identityBasis j d)=
    if i=j then (1:ℝ) else 0 := by
  classical
  rw [Finset.sum_eq_single i]
  · by_cases h:i=j
    · subst j;simp[identityBasis]
    · simp[identityBasis,h,Ne.symm h]
  · intro k _ ne;simp[identityBasis,ne.symm]
  · simp

def uniformModel (a : D → I → A) (b : D → J → B) (h : 0<Fintype.card D) :
    RealModel I J A B D where
  ampl := fun _ => Real.sqrt (1/(Fintype.card D:ℝ))
  basisA := fun _ =>identityBasis
  basisB := fun _ =>identityBasis
  labelA := fun x d =>a d x
  labelB := fun y d =>b d y
  norm := by
    have hp : 0<(Fintype.card D:ℝ) := by exact_mod_cast h
    simp only [Real.sq_sqrt (by positivity : 0≤1/(Fintype.card D:ℝ)),Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
    field_simp
  orthA := fun _ =>identity_orth
  orthB := fun _ =>identity_orth

theorem uniform_amp (a : D → I → A) (b : D → J → B) (h : 0<Fintype.card D)
    (x : I) (y : J) (i j : D) :
    (uniformModel a b h).amp x y i j =
      if i=j then Real.sqrt (1/(Fintype.card D:ℝ)) else 0 := by
  classical
  unfold RealModel.amp
  rw[Finset.sum_eq_single i]
  · by_cases z:i=j
    · subst j;simp[uniformModel,identityBasis]
    · simp[uniformModel,identityBasis,z,Ne.symm z]
  · intro k _ ne;simp[uniformModel,identityBasis,ne.symm]
  · simp

theorem uniform_born (a : D → I → A) (b : D → J → B) (h : 0<Fintype.card D) :
    (uniformModel a b h).born =
      ∑ d:D,(1/(Fintype.card D:ℝ)) • det (a d) (b d) := by
  classical funext x y u v
  unfold RealModel.born
  simp_rw [uniform_amp]
  have H (i:D) :
      (∑ j:D,if u=(uniformModel a b h).labelA x i ∧ v=(uniformModel a b h).labelB y j
        then (if i=j then Real.sqrt (1/(Fintype.card D:ℝ)) else 0)^2 else 0)=
       (1/(Fintype.card D:ℝ))*det (a i) (b i) x y u v := by
    rw[Finset.sum_eq_single i]
    · by_cases e:u=a i x∧v=b i y <;>simp[uniformModel,det,e,Real.sq_sqrt (by positivity : 0≤1/(Fintype.card D:ℝ))]
    · intro j _ ne;simp[ne.symm]
    · simp
  simp_rw[H]
  simp[Finset.sum_apply]

variable [Fintype E]

def directBasis (M : D → D → ℝ) (N : E → E → ℝ) : Sum D E → Sum D E → ℝ
  | .inl i,.inl j =>M i j
  | .inr i,.inr j =>N i j
  | _,_ =>0

theorem direct_orth (M : D → D → ℝ) (N : E → E → ℝ)
    (hM : ∀ i j,(∑ d,M i d*M j d)=if i=j then 1 else 0)
    (hN : ∀ i j,(∑ d,N i d*N j d)=if i=j then 1 else 0)
    (i j : Sum D E) : (∑ d,directBasis M N i d*directBasis M N j d)=
      if i=j then (1:ℝ) else 0 := by
  classical
  cases i <;>cases j <;>simp [Fintype.sum_sum_type,directBasis,hM,hN]

/-- A genuine coherent pure flag state and block-diagonal local bases
realize the convex mixture of two actual quantum behaviors. -/
def mixModel (M : RealModel I J A B D) (N : RealModel I J A B E)
    (t : ℝ) (ht : 0≤t) (hu : t≤1) : RealModel I J A B (Sum D E) where
  ampl := Sum.elim (fun d=>Real.sqrt (1-t)*M.ampl d) (fun d=>Real.sqrt t*N.ampl d)
  basisA := fun x=>directBasis (M.basisA x) (N.basisA x)
  basisB := fun y=>directBasis (M.basisB y) (N.basisB y)
  labelA := fun x=>Sum.elim (M.labelA x) (N.labelA x)
  labelB := fun y=>Sum.elim (M.labelB y) (N.labelB y)
  norm := by
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_pow,
      Real.sq_sqrt (sub_nonneg.mpr hu),Real.sq_sqrt ht,←Finset.mul_sum,M.norm,N.norm]
    ring
  orthA := by
    intro x i j
    have h:=direct_orth _ _ (M.orthA x) (N.orthA x) i j
    by_cases e:i=j <;>simp[e] at h ⊢ <;> exact h
  orthB := by
    intro y i j
    have h:=direct_orth _ _ (M.orthB y) (N.orthB y) i j
    by_cases e:i=j <;>simp[e] at h ⊢ <;> exact h

theorem mix_amp (M : RealModel I J A B D) (N : RealModel I J A B E)
    (t : ℝ) (ht : 0≤t) (hu : t≤1) (x : I) (y : J) (i j : Sum D E) :
    (mixModel M N t ht hu).amp x y i j =
      match i,j with
      | .inl i,.inl j =>Real.sqrt (1-t)*M.amp x y i j
      | .inr i,.inr j =>Real.sqrt t*N.amp x y i j
      | _,_ =>0 := by
  cases i <;>cases j <;>
    simp [RealModel.amp,mixModel,directBasis,Fintype.sum_sum_type,mul_assoc,Finset.mul_sum]

theorem mix_born (M : RealModel I J A B D) (N : RealModel I J A B E)
    (t : ℝ) (ht : 0≤t) (hu : t≤1) :
    (mixModel M N t ht hu).born=(1-t)•M.born+t•N.born := by
  classical funext x y a b
  unfold RealModel.born
  simp only [Fintype.sum_sum_type]
  simp only [mix_amp]
  simp only [mixModel,Sum.elim_inl,Sum.elim_inr,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hu),Real.sq_sqrt ht]
  simp [←mul_ite,←Finset.mul_sum]
  simp_rw [Finset.mul_sum,mul_ite,mul_zero]

theorem quantum_mix (p q : Beh I J A B) (hp : RealQuantum p) (hq : RealQuantum q)
    (t : ℝ) (ht : 0≤t) (hu : t≤1) : RealQuantum ((1-t)•p+t•q) := by
  obtain ⟨D,fd,M,rfl⟩:=hp
  obtain ⟨E,fe,N,rfl⟩:=hq
  letI := fd
  letI := fe
  refine ⟨Sum D E,inferInstance,mixModel M N t ht hu,?_⟩
  exact mix_born M N t ht hu

variable {I' J' B' : Type}

def reindexModel (M : RealModel I J A B D) (f : I'→I) (g : J'→J) :
    RealModel I' J' A B D where
  ampl:=M.ampl
  basisA:=M.basisA∘f
  basisB:=M.basisB∘g
  labelA:=M.labelA∘f
  labelB:=M.labelB∘g
  norm:=M.norm
  orthA:=fun x=>M.orthA (f x)
  orthB:=fun y=>M.orthB (g y)

theorem quantum_reindex (p : Beh I J A B) (hp : RealQuantum p) (f : I'→I) (g : J'→J) :
    RealQuantum (fun x y a b=>p (f x) (g y) a b) := by
  obtain ⟨D,fd,M,rfl⟩:=hp
  letI := fd
  exact ⟨D,fd,reindexModel M f g,rfl⟩

def relabelBModel (M : RealModel I J A B D) (f : B→B') : RealModel I J A B' D where
  ampl:=M.ampl
  basisA:=M.basisA
  basisB:=M.basisB
  labelA:=M.labelA
  labelB:=fun y j=>f (M.labelB y j)
  norm:=M.norm
  orthA:=M.orthA
  orthB:=M.orthB
end
end SettingSharp
