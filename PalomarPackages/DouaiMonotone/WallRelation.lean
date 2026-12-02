module
public import WallCore

@[expose] public section
namespace DouaiStar
open DouaiRankTwo Finset
variable {I : Type*} [DecidableEq I] {k : Nat}

/-- The dual row of the outer ray of a cone vanishes on the wall.
Reconstructing in another cone gives the reciprocal normal relation. -/
theorem outer_dual_ratio (F : Fan I k) (w:Finset I) (a c:I)
    (ha:a∉w) (hc:c∉w)
    (hσ:insert a w∈F.maxCones) (hτ:insert c w∈F.maxCones)
    (x:RVec k) :
    dotR (F.dual (insert a w) a) x=
      dotR (F.dual (insert a w) a) (castV (F.ray c))*
      dotR (F.dual (insert c w) c) x := by
  have hsum : ∑ r∈w,dotR (F.dual (insert c w) r) x*
      dotR (F.dual (insert a w) a) (castV (F.ray r))=0 := by
    apply sum_eq_zero
    intro r hr
    have hne : a≠r := fun he=>ha (he.symm ▸ hr)
    have hdual := F.dual_pair (insert a w) hσ a (mem_insert_self _ _) r (mem_insert_of_mem hr)
    rw [dot_cast,hdual,ite_eq_right hne]
    simp
  calc
    _ = dotR (F.dual (insert a w) a)
        (combo F.ray (insert c w) (fun r=>dotR (F.dual (insert c w) r) x)) := by
      rw [F.reconstruct _ hτ]
    _ = _ := by
      rw [dot_combo,sum_insert hc,hsum,add_zero]
      ring

theorem outer_dual_unit (F : Fan I k) (w:Finset I) (a c:I)
    (ha:a∉w) (hc:c∉w)
    (hσ:insert a w∈F.maxCones) (hτ:insert c w∈F.maxCones) :
    dotZ (F.dual (insert a w) a) (F.ray c)=1 ∨
    dotZ (F.dual (insert a w) a) (F.ray c)= -1 := by
  have h := outer_dual_ratio F w a c ha hc hσ hτ (castV (F.ray a))
  simp only [dot_cast] at h
  rw [F.dual_pair (insert a w) hσ a (mem_insert_self _ _) a (mem_insert_self _ _)] at h
  simp only [ite_true,Int.cast_one] at h
  have he : dotZ (F.dual (insert a w) a) (F.ray c)*
      dotZ (F.dual (insert c w) c) (F.ray a)=1 := by exact_mod_cast h.symm
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp he with h|h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- Distinct maximal cones sharing a wall lie on opposite sides.
The unit normal of one evaluates to −1 on the other's outer ray. -/
theorem wall_opposite (F : Fan I k) (w:Finset I) (a c:I)
    (ha:a∉w) (hc:c∉w) (hne:a≠c)
    (hσ:insert a w∈F.maxCones) (hτ:insert c w∈F.maxCones) :
    dotZ (F.dual (insert a w) a) (F.ray c)= -1 := by
  rcases outer_dual_unit F w a c ha hc hσ hτ with hplus|hminus
  · exfalso
    have hlocal : ∀ r∈w,∃ δ:ℝ,0<δ ∧ ∀ e:ℝ,0<e→e<δ→
        0<1+e*dotR (F.dual (insert a w) r) (castV (F.ray c)) := by
      intro r _
      exact small_pos 1 _ (by norm_num)
    obtain ⟨δ,hδ,hsmall⟩ := finite_small w _ hlocal
    let e : ℝ := δ/2
    have he0 : 0<e := by dsimp [e];linarith
    have heδ : e<δ := by dsimp [e];linarith
    let x : RVec k := fun j=>facePoint F w j+e*castV (F.ray c) j
    let z : I→ℝ := fun r=>dotR (F.dual (insert c w) r) x
    let y : I→ℝ := fun r=>dotR (F.dual (insert a w) r) x
    have hzn : ∀ r∈insert c w,0≤z r := by
      intro r hr
      have hp : z r=(if r∈w then 1 else 0)+e*(if r=c then 1 else 0) := by
        unfold z x
        rw [dot_add_smul,facePoint_coeff F hτ (subset_insert _ _) hr,dot_cast,
          F.dual_pair (insert c w) hτ r hr c (mem_insert_self _ _)]
        split<;>split<;>simp
      rw [hp]
      split<;>split<;>simp<;>linarith
    have hzc : 0<z c := by
      unfold z x
      rw [dot_add_smul,facePoint_coeff F hτ (subset_insert _ _) (mem_insert_self _ _),dot_cast,
        F.dual_pair (insert c w) hτ c (mem_insert_self _ _) c (mem_insert_self _ _)]
      simp [hc,he0]
    have hyn : ∀ r∈insert a w,0≤y r := by
      intro r hr
      unfold y x
      rw [dot_add_smul,facePoint_coeff F hσ (subset_insert _ _) hr]
      by_cases hm:r∈w
      · rw [ite_eq_left hm]
        exact (hsmall e he0 heδ r hm).le
      · have hr' : r=a := by
          rcases mem_insert.mp hr with he|he
          · exact he
          · exact (hm he).elim
        subst r
        rw [ite_eq_right ha,dot_cast,hplus]
        simp [he0.le]
    have heq : combo F.ray (insert c w) z=combo F.ray (insert a w) y := by
      unfold z y
      rw [F.reconstruct _ hτ,F.reconstruct _ hσ]
    have hc_mem := F.intersection (insert c w) hτ (insert a w) hσ z y hzn hyn heq c
      (mem_insert_self _ _) hzc
    simp [hc,hne.symm] at hc_mem
  · exact hminus

/-- At most two maximal cones can contain one codimension-one wall. -/
theorem wall_other_unique (F : Fan I k) (w:Finset I) (a c d:I)
    (ha:a∉w) (hc:c∉w) (hd:d∉w) (hac:a≠c) (had:a≠d)
    (hσ:insert a w∈F.maxCones) (hτ:insert c w∈F.maxCones)
    (hη:insert d w∈F.maxCones) :
    c=d := by
  by_contra hcd
  have h1 := wall_opposite F w a c ha hc hac hσ hτ
  have h2 := wall_opposite F w a d ha hd had hσ hη
  have h3 := wall_opposite F w c d hc hd hcd hτ hη
  have h := outer_dual_ratio F w a c ha hc hσ hτ (castV (F.ray d))
  simp only [dot_cast] at h
  rw [h1,h2,h3] at h
  norm_num at h

theorem reconstructZ (F : Fan I k) (σ:Finset I) (hσ:σ∈F.maxCones)
    (x:ZVec k) (j:Coord k) : ∑ r∈σ,dotZ (F.dual σ r) x*F.ray r j=x j := by
  have hh := congrFun (F.reconstruct σ hσ (castV x)) j
  change (∑ r∈σ,dotR (F.dual σ r) (castV x)*(F.ray r j:ℝ))=(x j:ℝ) at hh
  simp only [dot_cast] at hh
  exact_mod_cast hh

/-- Integral coefficients in the true relation across a wall exist
because each outer coordinate is a unit and the neighboring side is
negative. -/
theorem actual_integral_wall_relation (F : Fan I k) (w:Finset I) (a c:I)
    (ha:a∉w) (hc:c∉w) (hne:a≠c)
    (hσ:insert a w∈F.maxCones) (hτ:insert c w∈F.maxCones) :
    ∃ cf:I→ℤ,∀ j:Coord k,F.ray a j+F.ray c j=∑ r∈w,cf r*F.ray r j := by
  let cf : I→ℤ := fun r=>dotZ (F.dual (insert a w) r) (F.ray a)+
    dotZ (F.dual (insert a w) r) (F.ray c)
  refine ⟨cf,?_⟩
  have hzero : cf a=0 := by
    unfold cf
    rw [F.dual_pair (insert a w) hσ a (mem_insert_self _ _) a (mem_insert_self _ _),
      wall_opposite F w a c ha hc hne hσ hτ]
    norm_num
  intro j
  have h1 := reconstructZ F (insert a w) hσ (F.ray a) j
  have h2 := reconstructZ F (insert a w) hσ (F.ray c) j
  have hs : (∑ r∈insert a w,cf r*F.ray r j)=F.ray a j+F.ray c j := by
    simp only [cf,add_mul,sum_add_distrib,h1,h2]
  rw [sum_insert ha,hzero,zero_mul,zero_add] at hs
  exact hs.symm

#print axioms wall_opposite
#print axioms wall_other_unique
#print axioms actual_integral_wall_relation
end DouaiStar


