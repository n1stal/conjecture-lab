module
public import GisinProof.PRLatitude
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AllPartialPR
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 3000000
@[ext] structure Vec2 where
  x:ℝ
  y:ℝ
  unit:x^2+y^2=1

def dot2 (a b:Vec2) := a.x*b.x+a.y*b.y

def stereographic (r:ℝ) : Vec2 :=
  ⟨(1-r^2)/(1+r^2),2*r/(1+r^2),lat_unit r⟩

def rotate (a:Vec2) : Vec2 := ⟨-a.y,a.x,by nlinarith [a.unit]⟩

theorem dot_rotate (a b:Vec2) : dot2 (rotate a) (rotate b)=dot2 a b := by
  unfold dot2 rotate
  dsimp
  ring

theorem stereo_defect (r s:ℝ) :
    1-dot2 (stereographic r) (stereographic s) =
      2*(r-s)^2/((1+r^2)*(1+s^2)) := by
  unfold dot2 stereographic
  dsimp
  field_simp
  ring

theorem dot2_le_one (a b:Vec2) : dot2 a b≤1 := by
  unfold dot2
  nlinarith [a.unit,b.unit,sq_nonneg (a.x-b.x),sq_nonneg (a.y-b.y)]

def azimuth (m j:ℕ) : Vec2 :=
  if j≤m then stereographic ((j:ℝ)/m)
  else rotate (stereographic (((j-m:ℕ):ℝ)/m))

theorem az_right {m j:ℕ} (hm:0<m) (hj:m≤j) :
    azimuth m j=rotate (stereographic (((j-m:ℕ):ℝ)/m)) := by
  unfold azimuth
  split
  · have he:j=m:=by omega
    subst j
    have hmr : (m:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hm)
    ext <;> simp [stereographic,rotate,hmr] <;> norm_num
  · rfl

theorem az_first (m:ℕ) :
    (azimuth m 0).x=1 ∧ (azimuth m 0).y=0 := by
  simp [azimuth,stereographic]

theorem az_last {m:ℕ} (hm:0<m) :
    (azimuth m (2*m)).x=-(azimuth m 0).x ∧
    (azimuth m (2*m)).y=-(azimuth m 0).y := by
  have hmr : (m:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hm)
  rw [az_right hm (show m≤2*m by omega)]
  have he:2*m-m=m:=by omega
  rw [he]
  simp [rotate,stereographic,hmr,az_first] <;> norm_num

theorem az_defect_bound {m j:ℕ} (hm:0<m) (hj:j<2*m) :
    1-dot2 (azimuth m j) (azimuth m (j+1)) ≤ 2/(m:ℝ)^2 := by
  have hmr : (0:ℝ)<m := by exact_mod_cast hm
  have hden (r s:ℝ) : 1≤(1+r^2)*(1+s^2) := by
    nlinarith [sq_nonneg r,sq_nonneg s,mul_nonneg (sq_nonneg r) (sq_nonneg s)]
  have hg (r s:ℝ) (h:r-s=-(1/(m:ℝ))) :
      1-dot2 (stereographic r) (stereographic s) ≤ 2/(m:ℝ)^2 := by
    rw [stereo_defect,h]
    apply (div_le_iff₀ (by positivity : 0<(1+r^2)*(1+s^2))).2
    have hd:=mul_le_mul_of_nonneg_left (hden r s) (show (0:ℝ)≤2/(m:ℝ)^2 by positivity)
    convert hd using 1 <;> field_simp <;> ring
  by_cases hl:j<m
  · have h0:j≤m:=by omega
    have h1:j+1≤m:=by omega
    simp only [azimuth,h0,h1,ite_true]
    apply hg
    push_cast
    field_simp
    ring
  · rw [az_right hm (by omega),az_right hm (by omega),dot_rotate]
    apply hg
    have he:j+1-m=(j-m)+1:=by omega
    rw [he]
    push_cast
    field_simp
    ring

def azSum (m:ℕ) := ∑ j∈Finset.range (2*m), (1-dot2 (azimuth m j) (azimuth m (j+1)))

theorem azSum_nonneg (m:ℕ) : 0≤azSum m := by
  unfold azSum
  apply Finset.sum_nonneg
  intro j hj
  linarith [dot2_le_one (azimuth m j) (azimuth m (j+1))]

theorem azSum_bound {m:ℕ} (hm:0<m) : azSum m≤4/(m:ℝ) := by
  have hmr : (m:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hm)
  unfold azSum
  calc
    _ ≤ ∑ j∈Finset.range (2*m), 2/(m:ℝ)^2 := by
      apply Finset.sum_le_sum
      intro j hj
      exact az_defect_bound hm (Finset.mem_range.mp hj)
    _ = _ := by
      simp
      push_cast
      field_simp
      ring

#print axioms azSum_bound
end AllPartialPR
