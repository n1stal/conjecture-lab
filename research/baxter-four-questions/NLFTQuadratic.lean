module
public import NLFTSupport

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- Linear term of the true compact ordered product. -/
def polyPart (F:ℤ→ℂ)(lo:ℤ)(n:ℕ):Laurent :=
  ∑ i ∈ Finset.range n,mono (lo+(i:ℤ)) (F (lo+(i:ℤ)))

@[simp] lemma polyPart_zero (F:ℤ→ℂ)(lo:ℤ):polyPart F lo 0=0:=by simp [polyPart]
lemma polyPart_succ (F:ℤ→ℂ)(lo:ℤ)(n:ℕ):
    polyPart F lo (n+1)=polyPart F lo n+mono (lo+(n:ℤ)) (F (lo+(n:ℤ))) := by
  simp [polyPart,Finset.sum_range_succ]

lemma polyPart_support (F:ℤ→ℂ)(lo:ℤ)(n:ℕ):
    HasSupport (polyPart F lo n) (fun j=>lo≤j ∧ j<lo+(n:ℤ)) := by
  induction n with
  | zero => rw [polyPart_zero];exact support_zero _
  | succ n ih =>
    rw [polyPart_succ]
    have h:HasSupport (polyPart F lo n) (fun j=>lo≤j ∧ j<lo+((n+1:ℕ):ℤ)) :=
      support_weaken ih (fun j hj=>by push_cast;omega)
    exact support_add h (support_mono _ _ _ (by push_cast;omega))

theorem polyPart_coef (F:ℤ→ℂ)(lo:ℤ)(n:ℕ)(j:ℤ):
    coef (polyPart F lo n) j=if lo≤j ∧ j<lo+(n:ℤ) then F j else 0 := by
  induction n with
  | zero => simp [show ¬(lo≤j ∧ j<lo) by omega]
  | succ n ih =>
    rw [polyPart_succ,coef_add,ih,coef_mono]
    by_cases he:lo+(n:ℤ)=j
    · subst j
      simp [show (lo≤lo+(n:ℤ) ∧ lo+(n:ℤ)<lo+((n+1:ℕ):ℤ)) by push_cast;omega]
    · rw [ite_eq_right he,add_zero]
      have hh:(lo≤j ∧ j<lo+(n:ℤ))↔(lo≤j ∧ j<lo+((n+1:ℕ):ℤ)):=by push_cast;omega
      simp [hh]

lemma polyPart_add (F:ℤ→ℂ)(lo:ℤ)(n m:ℕ):
    polyPart F lo (n+m)=polyPart F lo n+polyPart F (lo+(n:ℤ)) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show n+(m+1)=n+m+1 by omega,polyPart_succ,ih,polyPart_succ,add_assoc]
    rw [show lo+((n+m:ℕ):ℤ)=lo+(n:ℤ)+(m:ℤ) by push_cast;ring]

lemma polyPart_norm_le (F:ℤ→ℂ)(lo:ℤ)(n:ℕ):
    Wnorm (polyPart F lo n)≤blockMass F lo n := by
  unfold polyPart blockMass
  exact (Wnorm_sum _ _).trans_eq (by simp_rw [Wnorm_mono])

lemma polyPart_shift (F:ℤ→ℂ)(lo t:ℤ)(n:ℕ)(G:ℤ→ℂ)
    (h:∀ k,F (k+t)=G k):
    polyPart F (lo+t) n=shift t (polyPart G lo n) := by
  unfold polyPart shift
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mono_mul_mono,one_mul,show lo+t+(i:ℤ)=lo+(i:ℤ)+t by ring,h]
  congr 1
  ring

lemma polyPart_scale (F:ℤ→ℂ)(c:ℂ)(lo:ℤ)(n:ℕ):
    polyPart (fun j=>c*F j) lo n=scalar c*polyPart F lo n := by
  unfold polyPart scalar
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mono_mul_mono,zero_add]

lemma project_eq_zero_of_disjoint (p:Laurent)(P Q:ℤ→Prop)
    (hp:HasSupport p Q)(hn:∀ j,Q j→¬P j):project P p=0 := by
  apply laurent_ext
  intro j
  by_cases hj:P j
  · rw [coef_project,ite_eq_left hj,coef_zero]
    exact coef_zero_of_support hp (fun hq=>hn j hq hj)
  · simp [coef_project,hj]

lemma project_neg (P:ℤ→Prop)(p:Laurent):project P (-p)= -(project P p) := by
  apply laurent_ext
  intro j
  by_cases h:P j <;> simp [coef_project,h]

/-- Second order term (diagonal) of the true compact transfer product. -/
def quadPart (F:ℤ→ℂ)(lo:ℤ):ℕ→Laurent
  | 0=>0
  | n+1=>quadPart F lo n-polyPart F lo n*reflect (mono (lo+(n:ℤ)) (F (lo+(n:ℤ))))

@[simp] lemma quadPart_zero (F:ℤ→ℂ)(lo:ℤ):quadPart F lo 0=0:=rfl
lemma quadPart_succ (F:ℤ→ℂ)(lo:ℤ)(n:ℕ):
    quadPart F lo (n+1)=quadPart F lo n-polyPart F lo n*reflect (mono (lo+(n:ℤ)) (F (lo+(n:ℤ)))):=rfl

/-- Exact negative-frequency projection of the true quadratic term. -/
theorem quadPart_projection (F:ℤ→ℂ)(lo:ℤ)(n:ℕ):
    quadPart F lo n= -(project (fun j=>j<0) (polyPart F lo n*reflect (polyPart F lo n))) := by
  induction n with
  | zero => apply laurent_ext; intro j; simp [coef_project]
  | succ n ih =>
    let P:=polyPart F lo n
    let u:=mono (lo+(n:ℤ)) (F (lo+(n:ℤ)))
    let k:ℤ:=lo+(n:ℤ)
    have hP:HasSupport P (fun j=>lo≤j ∧ j<k):=polyPart_support F lo n
    have hu:HasSupport u (fun j=>j=k):=support_mono _ _ _ rfl
    have h₁:HasSupport (P*reflect u) (fun j=>j<0):=
      support_mul hP (support_reflect hu) (fun i j hi hj=>by omega)
    have h₂:HasSupport (u*reflect P) (fun j=>0≤j):=
      support_mul hu (support_reflect hP) (fun i j hi hj=>by omega)
    have h₃:HasSupport (u*reflect u) (fun j=>0≤j):=
      support_mul hu (support_reflect hu) (fun i j hi hj=>by omega)
    rw [quadPart_succ,ih,polyPart_succ]
    change -(project (fun j=>j<0) (P*reflect P))-P*reflect u=
      -(project (fun j=>j<0) ((P+u)*reflect (P+u)))
    rw [reflect_add,show (P+u)*(reflect P+reflect u)=
      P*reflect P+P*reflect u+u*reflect P+u*reflect u by ring]
    repeat rw [project_add]
    rw [project_eq_self h₁,
      project_eq_zero_of_disjoint _ _ _ h₂ (fun j hj=>by omega),
      project_eq_zero_of_disjoint _ _ _ h₃ (fun j hj=>by omega)]
    ring

lemma quadPart_norm_le (F:ℤ→ℂ)(lo:ℤ)(n:ℕ):
    Wnorm (quadPart F lo n)≤Wnorm (polyPart F lo n*reflect (polyPart F lo n)) := by
  rw [quadPart_projection,Wnorm_neg]
  exact Wnorm_project _ _

lemma quadPart_add (F:ℤ→ℂ)(lo:ℤ)(n m:ℕ):
    quadPart F lo (n+m)=quadPart F lo n+quadPart F (lo+(n:ℤ)) m-
      polyPart F lo n*reflect (polyPart F (lo+(n:ℤ)) m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show n+(m+1)=n+m+1 by omega,quadPart_succ,ih,quadPart_succ,
      polyPart_add,polyPart_succ,reflect_add]
    rw [show lo+((n+m:ℕ):ℤ)=lo+(n:ℤ)+(m:ℤ) by push_cast;ring]
    ring

lemma quadPart_shift (F:ℤ→ℂ)(lo t:ℤ)(n:ℕ)(G:ℤ→ℂ)
    (h:∀ k,F (k+t)=G k):
    quadPart F (lo+t) n=quadPart G lo n := by
  rw [quadPart_projection,quadPart_projection,polyPart_shift F lo t n G h,
    reflect_shift,shift_mul,add_neg_cancel,shift_zero]

lemma quadPart_scale_real (F:ℤ→ℂ)(c:ℝ)(lo:ℤ)(n:ℕ):
    quadPart (fun j=>(c:ℂ)*F j) lo n=scalar ((c:ℂ)^2)*quadPart F lo n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [quadPart_succ,quadPart_succ,ih,polyPart_scale]
    rw [show mono (lo+(n:ℤ)) ((c:ℂ)*F (lo+(n:ℤ)))=
        scalar (c:ℂ)*mono (lo+(n:ℤ)) (F (lo+(n:ℤ))) by simp [scalar,mono_mul_mono]]
    rw [reflect_mul,reflect_scalar,show star (c:ℂ)=(c:ℂ) by simp,show scalar ((c:ℂ)^2)=scalar (c:ℂ)*scalar (c:ℂ) by simp [pow_two,scalar,mono_mul_mono]]
    ring

#print axioms polyPart_coef
#print axioms quadPart_projection
#print axioms quadPart_add
#print axioms quadPart_shift
#print axioms quadPart_scale_real
end BaxterNLFT
end
