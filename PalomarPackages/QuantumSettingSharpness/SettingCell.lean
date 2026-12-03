module
public import SettingCore
public import Mathlib.Data.Finset.Erase
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace SettingSharp
open scoped BigOperators
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {I J A : Type}[Fintype I][Fintype J]

/-- A coordinate cell consists of all words satisfying its fixed symbols.
Free coordinates impose no diagonal outcome condition. -/
structure Cell (I A : Type) where
  fixed : Finset I
  target : I→A

def Cell.Contains (C : Cell I A) (a:I→A) : Prop :=
  ∀x∈C.fixed,a x=C.target x

theorem Cell.target_mem (C:Cell I A):C.Contains C.target:=fun _ _=>rfl

def Cell.ell (C:Cell I A):AddForm I A where
  c := -1
  u x a := by classical exact if x∈C.fixed ∧ a≠C.target x then 1 else 0

theorem Cell.ell_target (C:Cell I A):C.ell.eval C.target= -1:=by
  classical simp[Cell.ell,AddForm.eval]

theorem Cell.ell_nonneg (C:Cell I A)(a:I→A)(h:¬C.Contains a):0≤C.ell.eval a:=by
  classical
  obtain ⟨x,hx,ha⟩:∃x∈C.fixed,a x≠C.target x:=by
    by_contra z
    exact h (fun i hi=>by by_contra e;exact z ⟨i,hi,e⟩)
  have nonnegative(i:I):0≤C.ell.u i (a i):=by
    by_cases h:i∈C.fixed∧a i≠C.target i <;>simp[Cell.ell,h]
  have p : C.ell.u x (a x) ≤ ∑i,C.ell.u i (a i):=
    Finset.single_le_sum (f:=fun i=>C.ell.u i (a i)) (fun i _=>nonnegative i) (Finset.mem_univ x)
  have one : C.ell.u x (a x)=1:=by simp[Cell.ell,hx,ha]
  rw[one] at p
  change 0≤ -1+(∑i,C.ell.u i (a i))
  linarith

theorem Cell.ell_mem (C:Cell I A)(a:I→A)(h:C.Contains a):
    C.ell.eval a= -1:=by
  classical
  have e (x:I):C.ell.u x (a x)=0:=by
    by_cases hx:x∈C.fixed
    · simp[Cell.ell,hx,h x hx]
    · simp[Cell.ell,hx]
  change -1+(∑x,C.ell.u x (a x))= -1
  simp[e]

theorem Cell.min_eq (C:Cell I A)(a:I→A):
    min 0 (C.ell.eval a)=(by classical exact if C.Contains a then -1 else 0) := by
  classical
  by_cases h:C.Contains a
  · simp[h,C.ell_mem _ h]
  · simp[h,min_eq_left (C.ell_nonneg _ h)]

theorem Cell.patch_tie (C:Cell I A)(x:I)(a:A)(hx:x∈C.fixed)(ha:a≠C.target x):
    C.ell.eval (patch C.target x a)=0:=by
  rw[AddForm.eval_patch,C.ell_target]
  simp[Cell.ell,hx,ha]

theorem Cell.free_patch (C:Cell I A)(a:I→A)(x:I)(v:A)(hx:x∉C.fixed):
    C.ell.eval (patch a x v)=C.ell.eval a:=by
  rw[AddForm.eval_patch]
  simp[Cell.ell,hx]

/-- The tie hyperplane of a nontrivial mismatch cell determines its entire
additive slope uniquely up to scale. -/
theorem Cell.tie_normal (C:Cell I A)(hfix:C.fixed.Nonempty)
    (alt:∀u:A,∃v:A,v≠u)(H:AddForm I A)
    (hH:∀a:I→A,C.ell.eval a=0→H.eval a=0):
    ∃k:ℝ,∀a:I→A,H.eval a=k*C.ell.eval a:=by
  classical
  let k:ℝ:= -H.eval C.target
  have dif (x:I)(v:A):H.u x v-H.u x (C.target x)=k*C.ell.u x v:=by
    by_cases hx:x∈C.fixed
    · by_cases hv:v=C.target x
      · simp[hv,Cell.ell]
      · have z:=hH _ (C.patch_tie x v hx hv)
        rw[AddForm.eval_patch] at z
        simp[Cell.ell,hx,hv,k]
        linarith
    · obtain ⟨y,hy⟩:=hfix
      obtain ⟨w,hw⟩:=alt (C.target y)
      have ne:x≠y:=fun e=>hx (e.symm▸hy)
      let b:=patch C.target y w
      have hb:C.ell.eval b=0:=C.patch_tie y w hy hw
      have hc:C.ell.eval (patch b x v)=0:=by rw[C.free_patch _ _ _ hx,hb]
      have p:=hH b hb
      have q:=hH _ hc
      rw[AddForm.eval_patch,p,show b x=C.target x from patch_ne _ _ ne] at q
      simp[Cell.ell,hx]
      linarith
  refine ⟨k,?_⟩
  intro a
  have sum : (∑x,(H.u x (a x)-H.u x (C.target x)))= k*∑x,C.ell.u x (a x):=by
    rw[Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _=>dif x (a x))
  calc
    H.eval a = H.eval C.target + ∑x,(H.u x (a x)-H.u x (C.target x)) := by
      simp[AddForm.eval,Finset.sum_sub_distrib]
    _ = H.eval C.target + k*(∑x,C.ell.u x (a x)) := by rw[sum]
    _ = k*C.ell.eval a := by
      change H.eval C.target + (-H.eval C.target)*(∑x,C.ell.u x (a x)) =
        (-H.eval C.target)*(-1+∑x,C.ell.u x (a x))
      ring

def cellForm (cells:J→Cell I A):BellForm I J A where
  h:=⟨1,fun _ _=>0⟩
  ell y:=(cells y).ell

theorem cell_weighted (cells:J→Cell I A)(a:I→A)(y:J)
    (hy:(cells y).Contains a)
    (unique:∀z:J,(cells z).Contains a→z=y)(k:J→ℝ):
    (∑z,k z*(cellForm cells).minPart z a)= -k y:=by
  classical
  rw[Finset.sum_eq_single y]
  · simp[BellForm.minPart,cellForm,(cells y).min_eq,hy]
  · intro z _ ne
    have h:¬(cells z).Contains a:=fun p=>ne (unique z p)
    simp[BellForm.minPart,cellForm,(cells z).min_eq,h]
  · simp

/-- General line-cell partition facet certificate credited to the source.
A complete line in each coordinate forces every additive cell-constant
function to be globally constant. -/
theorem cell_laws (cells:J→Cell I A)
    (part:∀a:I→A,∃y:J,(cells y).Contains a∧∀z:J,(cells z).Contains a→z=y)
    (fixed:∀y:J,(cells y).fixed.Nonempty)
    (line:∀x:I,∃y:J,∀v:A,(cells y).Contains (patch (cells y).target x v))
    (alt:∀u:A,∃v:A,v≠u):NormalLaws (cellForm cells):=by
  classical
  have own (a:I→A)(y:J)(hy:(cells y).Contains a):
      ∀z:J,(cells z).Contains a→z=y:=by
    obtain ⟨w,hw,hu⟩:=part a
    intro z hz
    exact (hu z hz).trans (hu y hy).symm
  constructor
  · intro a
    obtain ⟨y,hy,huniq⟩:=part a
    have e:=cell_weighted cells a y hy huniq (fun _=>1)
    simp only[one_mul] at e
    change 1+(∑x:I,(0:ℝ))= -(∑y,(cellForm cells).minPart y a)
    rw[e]
    simp
  · intro y H hh
    exact (cells y).tie_normal (fixed y) alt H hh
  · intro k H hh
    have Hval(a:I→A)(y:J)(hy:(cells y).Contains a):H.eval a= -k y:=
      (hh a).trans (cell_weighted cells a y hy (own a y hy) k)
    have const(x:I)(u v:A):H.u x u=H.u x v:=by
      obtain ⟨y,hy⟩:=line x
      have p:=Hval (patch (cells y).target x u) y (hy u)
      have q:=Hval (patch (cells y).target x v) y (hy v)
      rw[AddForm.eval_patch] at p q
      linarith
    intro y z
    have e : H.eval (cells y).target=H.eval (cells z).target:=by
      unfold AddForm.eval
      congr 1
      exact Finset.sum_congr rfl (fun x _=>const x _ _)
    rw[Hval _ y (cells y).target_mem,Hval _ z (cells z).target_mem] at e
    linarith
  · intro y
    exact ⟨(cells y).target,by change (cells y).ell.eval (cells y).target≠0
                               rw[Cell.ell_target];norm_num⟩

def cell_double (cells:J→Cell I A)(N:NormalLaws (cellForm cells))
    (y:J)(x z:I)(hx:x∈(cells y).fixed)(hz:z∈(cells y).fixed)(ne:x≠z)
    (a v:A)(ha:a≠(cells y).target x)(hv:v≠(cells y).target z):
    DoubleTie (cellForm cells):=by
  let C:=cells y
  refine buildDoubleTie _ N (patch C.target x a) (patch C.target z v) x y
    (C.patch_tie x a hx ha) (C.patch_tie z v hz hv) ?_
  change C.ell.u x (patch C.target x a x)≠C.ell.u x (patch C.target z v x)
  rw[patch_same,patch_ne _ _ ne]
  classical simp[Cell.ell,C,hx,ha]
end
end SettingSharp
