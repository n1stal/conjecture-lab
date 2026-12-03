module
public import SettingPhysical
@[expose] public section
namespace SettingSharp
open scoped BigOperators Pointwise Classical
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {I J A : Type}

def radius (r : ℝ) : ℝ := Real.sqrt (1+r^2)
theorem radius_pos (r : ℝ) : 0 < radius r := by unfold radius; positivity
theorem radius_sq (r : ℝ) : radius r ^ 2 = 1+r^2 := Real.sq_sqrt (by positivity)

def rotRaw (r : ℝ) : Bool → Bool → ℝ
  | false,false=>1
  | false,true=>r
  | true,false=>-r
  | true,true=>1

def rot (r : ℝ) (i d : Bool) : ℝ := rotRaw r i d/radius r

theorem rot_dot (r q : ℝ) (i j : Bool) :
    (∑ d:Bool,rot r i d*rot q j d) =
      (∑ d:Bool,rotRaw r i d*rotRaw q j d)/(radius r*radius q) := by
  rw[div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  unfold rot
  ring

theorem rot_orth (r : ℝ) (i j : Bool) :
    (∑ d:Bool,rot r i d*rot r j d)=if i=j then (1:ℝ) else 0 := by
  rw[rot_dot]
  have hr:radius r*radius r=1+r^2:=by rw[←pow_two,radius_sq]
  rw[hr,Fintype.sum_bool]
  cases i <;>cases j <;>simp[rotRaw] <;>field_simp <;>ring

def label (a a' : A) : Bool → A
  | false =>a
  | true =>a'

def qubitModel (s t : Word I J A) (r : I→ℝ) (q : J→ℝ) :
    RealModel I J A Bool Bool where
  ampl := fun _=>Real.sqrt (1/2)
  basisA := fun x=>rot (r x)
  basisB := fun y=>rot (q y)
  labelA := fun x=>label (s.1 x) (t.1 x)
  labelB := fun y=>label (s.2 y) (t.2 y)
  norm := by rw[Fintype.sum_bool];norm_num[Real.sq_sqrt]
  orthA := by
    intro x i j
    have h:=rot_orth (r x) i j
    by_cases e:i=j <;>simp[e] at h ⊢ <;>exact h
  orthB := by
    intro y i j
    have h:=rot_orth (q y) i j
    by_cases e:i=j <;>simp[e] at h ⊢ <;>exact h

def mismatch (r q : ℝ) : ℝ := (r-q)^2/((1+r^2)*(1+q^2))

def prob (r q : ℝ) (i j : Bool) : ℝ :=
  if i=j then (1-mismatch r q)/2 else mismatch r q/2

theorem qubit_prob (s t : Word I J A) (r : I→ℝ) (q : J→ℝ)
    (x : I) (y : J) (i j : Bool) :
    ((qubitModel s t r q).amp x y i j)^2=prob (r x) (q y) i j := by
  have amp : (qubitModel s t r q).amp x y i j =
      Real.sqrt (1/2)* (∑d:Bool,rot (r x) i d*rot (q y) j d) := by
    unfold RealModel.amp
    rw[Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    change Real.sqrt (1/2)*rot (r x) i d*rot (q y) j d=_
    ring
  rw[amp,rot_dot,mul_pow,div_pow,mul_pow,radius_sq,radius_sq,Real.sq_sqrt (by norm_num : (0:ℝ)≤1/2)]
  rw[Fintype.sum_bool]
  cases i <;>cases j <;>simp[rotRaw,prob,mismatch] <;>field_simp <;>ring

/-- Raw Born probabilities grouped to the original outcome alphabets. The
two same-index terms have weight (1-d)/2 and the two cross terms d/2. -/
def qubitBeh (s t : Word I J A) (r : I→ℝ) (q : J→ℝ) : Beh I J A Bool :=
  fun x y a b =>
    (1-mismatch (r x) (q y))/2 * (det s.1 s.2 x y a b+det t.1 t.2 x y a b) +
    mismatch (r x) (q y)/2 * (det s.1 t.2 x y a b+det t.1 s.2 x y a b)

theorem qubit_born (s t : Word I J A) (r : I→ℝ) (q : J→ℝ) :
    (qubitModel s t r q).born=qubitBeh s t r q := by
  classical funext x y a b
  unfold RealModel.born
  simp_rw[qubit_prob]
  have term (i j:Bool):
      (if a=(qubitModel s t r q).labelA x i ∧ b=(qubitModel s t r q).labelB y j
        then prob (r x) (q y) i j else 0) =
      prob (r x) (q y) i j *
        det (fun z=>(qubitModel s t r q).labelA z i)
          (fun z=>(qubitModel s t r q).labelB z j) x y a b := by
    unfold det
    by_cases h:a=(qubitModel s t r q).labelA x i ∧ b=(qubitModel s t r q).labelB y j
    · rw[ite_eq_left h,ite_eq_left h,mul_one]
    · rw[ite_eq_right h,ite_eq_right h,mul_zero]
  simp_rw[term,Fintype.sum_bool]
  simp[qubitBeh,qubitModel,label,prob]
  ring

theorem qubit_quantum (s t : Word I J A) (r : I→ℝ) (q : J→ℝ) :
    RealQuantum (qubitBeh s t r q) := by
  rw[←qubit_born]
  exact quantum_model _

/-- Four deterministic tables give a single-cell mixed setting contrast. -/
def pairDelta (s t : Word I J A) (x : I) (y : J) : Beh I J A Bool :=
  det s.1 s.2 + det (patch s.1 x (t.1 x)) (patch s.2 y (t.2 y)) -
  det s.1 (patch s.2 y (t.2 y)) - det (patch s.1 x (t.1 x)) s.2

theorem delta_off_left (s t : Word I J A) (x i : I) (y j : J)
    (h : i≠x) (a:A) (b:Bool) : pairDelta s t x y i j a b=0 := by
  classical simp[pairDelta,det,patch_ne _ _ h] <;>ring

theorem delta_off_right (s t : Word I J A) (x i : I) (y j : J)
    (h : j≠y) (a:A) (b:Bool) : pairDelta s t x y i j a b=0 := by
  classical simp[pairDelta,det,patch_ne _ _ h] <;>ring

theorem delta_at (s t : Word I J A) (x : I) (y : J) (a:A) (b:Bool) :
    pairDelta s t x y x y a b =
      det s.1 s.2 x y a b+det t.1 t.2 x y a b-
      det s.1 t.2 x y a b-det t.1 s.2 x y a b := by
  classical
  unfold pairDelta
  simp only[Pi.add_apply,Pi.sub_apply,det,patch_same]
  by_cases h00:a=s.1 x∧b=s.2 y <;>by_cases h01:a=s.1 x∧b=t.2 y <;>
    by_cases h10:a=t.1 x∧b=s.2 y <;>by_cases h11:a=t.1 x∧b=t.2 y <;>
    simp[h00,h01,h10,h11]

variable [Fintype I] [Fintype J]

/-- Actual qubit behavior is in the ordinary local linear span via explicit
four-deterministic-word contrasts. This eliminates any assumed
nonsignalling-affine-hull or closure oracle. -/
theorem qubit_expand (s t : Word I J A) (r : I→ℝ) (q : J→ℝ) :
    qubitBeh s t r q = (1/2:ℝ)•det s.1 s.2+(1/2:ℝ)•det t.1 t.2 -
      ∑ x,∑ y,(mismatch (r x) (q y)/2)•pairDelta s t x y := by
  classical funext i j a b
  simp only[Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  rw[Finset.sum_eq_single i]
  · rw[Finset.sum_eq_single j]
    · rw[delta_at]
      unfold qubitBeh
      ring
    · intro y _ ne
      rw[delta_off_right _ _ _ _ _ _ (Ne.symm ne),mul_zero]
    · simp
  · intro x _ ne
    apply Finset.sum_eq_zero
    intro y _
    rw[delta_off_left _ _ _ _ _ _ (Ne.symm ne),mul_zero]
  · simp

variable [Fintype A]

theorem qubit_mass (s t : Word I J A) (r : I→ℝ) (q : J→ℝ) (x:I) (y:J) :
    mass x y (qubitBeh s t r q)=1 := by
  rw[qubit_expand]
  simp only[map_sub,map_add,map_smul,smul_eq_mul,map_sum,mass_det]
  have d (i:I) (j:J):mass x y (pairDelta s t i j)=0:=by
    simp[pairDelta]
  simp[d]
  norm_num

def interaction (F : BellForm I J A) (s t : Word I J A) (x:I) (y:J) : ℝ :=
  (bit (t.2 y)-bit (s.2 y))*((F.ell y).u x (s.1 x)-(F.ell y).u x (t.1 x))

theorem delta_score (F : BellForm I J A) (s t : Word I J A) (x0:I) (y0:J) (x:I) (y:J) :
    rawScore F x0 y0 (pairDelta s t x y)=-interaction F s t x y := by
  simp only[pairDelta,map_sub,map_add,rawScore_det]
  rw [BellForm.detScore_patch F (patch s.1 x (t.1 x)),BellForm.detScore_patch F s.1]
  rw[AddForm.eval_patch]
  unfold interaction
  ring

theorem qubit_score (F : BellForm I J A) (s t : Word I J A) (x0:I) (y0:J)
    (r : I→ℝ) (q : J→ℝ) :
    rawScore F x0 y0 (qubitBeh s t r q) =
      F.detScore s/2+F.detScore t/2+
        (∑ x,∑ y,interaction F s t x y*mismatch (r x) (q y))/2 := by
  rw[qubit_expand]
  simp only[map_add,map_sub,map_smul,smul_eq_mul,map_sum,rawScore_det,delta_score]
  have he : (∑ x:I,∑ y:J,mismatch (r x) (q y)/2 * -interaction F s t x y)=
      -((∑ x:I,∑ y:J,interaction F s t x y*mismatch (r x) (q y))/2) := by
    calc
      _=∑x:I,∑y:J,-(interaction F s t x y*mismatch (r x) (q y)/2) := by
        apply Finset.sum_congr rfl;intro x _
        apply Finset.sum_congr rfl;intro y _;ring
      _= -(∑x:I,∑y:J,interaction F s t x y*mismatch (r x) (q y)/2) := by simp[Finset.sum_neg_distrib]
      _= _ := by simp_rw[div_eq_mul_inv,Finset.sum_mul]
  rw[he]
  ring
end
end SettingSharp
