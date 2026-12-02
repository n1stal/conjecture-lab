module
public import InterceptHV

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix Classical
variable {D:Type*} [Fintype D] [DecidableEq D]
namespace InterceptData
variable (S:InterceptData D)

theorem lower_mem (i:D) : lower i∈S.normals :=
  mem_insert_of_mem (mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem upper_mem : S.upper∈S.normals := mem_insert_self _ _

theorem upper_not_lower : S.upper∉(Finset.univ.image (lower (D:=D))) := by
  intro h
  obtain ⟨i,_,hi⟩:=mem_image.mp h
  exact S.upper_ne_lower i hi.symm

theorem sum_normals {M:Type*} [AddCommMonoid M] (f:LV D→M) :
    ∑ u∈S.normals,f u=f S.upper+∑ i:D,f (lower i) := by
  unfold normals
  rw [sum_insert S.upper_not_lower,sum_image (fun _ _ _ _ he=>lower_inj he)]

/-- Every actual support normal of this intercept simplex has a
strict point against all the other actual support normals. -/
theorem strict_normals [Nonempty D] :
    ∀ u∈S.normals,∃ x:RV D,scalar (castVec u) x=1 ∧
      ∀ v∈S.normals,v≠u→scalar (castVec v) x<1 := by
  intro u hu
  rcases mem_insert.mp hu with rfl|hu
  · let a:ℝ:=∑ i,(S.upper i:ℝ)
    have ha:0<a:=sum_pos (fun i _=>by exact_mod_cast S.upper_pos i) Finset.univ_nonempty
    let x:RV D:=fun _=>a⁻¹
    refine ⟨x,?_,?_⟩
    · change (∑ i,(S.upper i:ℝ)*a⁻¹)=1
      rw [←sum_mul]
      exact mul_inv_cancel₀ ha.ne'
    · intro v hv hne
      obtain ⟨i,_,rfl⟩:=mem_image.mp ((mem_insert.mp hv).resolve_left hne)
      rw [scalar_lower]
      dsimp [x]
      linarith [inv_pos.mpr ha]
  · obtain ⟨i,_,rfl⟩:=mem_image.mp hu
    let x:RV D:=fun j=>if j=i then -1 else 0
    refine ⟨x,?_,?_⟩
    · rw [scalar_lower]
      simp [x]
    · intro v hv hne
      rcases mem_insert.mp hv with rfl|hv
      · change (∑ j,(S.upper j:ℝ)*x j)<1
        simp [x,mul_ite]
        have hh:(0:ℝ)<(S.upper i:ℝ):=by exact_mod_cast S.upper_pos i
        linarith
      · obtain ⟨j,_,rfl⟩:=mem_image.mp hv
        have hji:j≠i:=fun he=>hne (he ▸ rfl)
        rw [scalar_lower]
        simp [x,hji]

noncomputable def prob (u:LV D) : ℝ :=
  if u=S.upper then (S.M:ℝ)⁻¹ else ∑ i:D,if u=lower i then (S.d i:ℝ)⁻¹ else 0

theorem prob_upper : S.prob S.upper=(S.M:ℝ)⁻¹ := by simp [prob]

theorem prob_lower (i:D) : S.prob (lower i)=(S.d i:ℝ)⁻¹ := by
  unfold prob
  rw [ite_eq_right (S.upper_ne_lower i).symm]
  rw [sum_eq_single i]
  · simp
  · intro j _ hji
    have hne:lower i≠lower j:=fun h=>hji (lower_inj h).symm
    simp [hne]
  · simp

theorem prob_pos (u:LV D) (hu:u∈S.normals) : 0<S.prob u := by
  rcases mem_insert.mp hu with rfl|hu
  · rw [S.prob_upper]
    exact inv_pos.mpr (by exact_mod_cast S.Mpos)
  · obtain ⟨i,_,rfl⟩:=mem_image.mp hu
    rw [S.prob_lower]
    exact inv_pos.mpr (by exact_mod_cast S.positive i)

theorem upper_eq_mul_inv (i:D) : (S.upper i:ℝ)=(S.M:ℝ)*(S.d i:ℝ)⁻¹ := by
  have he:(S.upper i:ℝ)*(S.d i:ℝ)=(S.M:ℝ):=by exact_mod_cast S.upper_mul i
  have hn:(S.d i:ℝ)≠0:=by exact_mod_cast (S.positive i).ne'
  rw [←he,mul_assoc,mul_inv_cancel₀ hn,mul_one]

theorem prob_sum : ∑ u∈S.normals,S.prob u=1 := by
  rw [S.sum_normals,S.prob_upper]
  simp_rw [S.prob_lower]
  have he:(∑ i,(S.upper i:ℝ))+1=(S.M:ℝ):=by exact_mod_cast S.sum_upper_int
  simp_rw [S.upper_eq_mul_inv] at he
  rw [←mul_sum] at he
  have hM:(S.M:ℝ)≠0:=by exact_mod_cast S.Mpos.ne'
  apply mul_left_cancel₀ hM
  rw [mul_add,mul_inv_cancel₀ hM,mul_one]
  linarith

noncomputable def supportScale (h:LV D→ℝ) : ℝ :=
  ∑ u∈S.normals,S.prob u*h u

noncomputable def supportShift (h:LV D→ℝ) : RV D :=
  fun i=>S.supportScale h-h (lower i)

/-- Every support perturbation of this simplex is an exact translate
and scalar dilation of its original support body. The affine
constraint equality holds for every real support array. -/
theorem support_decompose (h:LV D→ℝ) (u:LV D) (hu:u∈S.normals) :
    h u=S.supportScale h+scalar (castVec u) (S.supportShift h) := by
  rcases mem_insert.mp hu with rfl|hu
  · unfold supportShift
    change h S.upper=S.supportScale h+∑ i,(S.upper i:ℝ)*(S.supportScale h-h (lower i))
    simp_rw [mul_sub,sum_sub_distrib]
    rw [←sum_mul]
    have hs:(∑ i,(S.upper i:ℝ))+1=(S.M:ℝ):=by exact_mod_cast S.sum_upper_int
    have he:(S.M:ℝ)*S.supportScale h=
      h S.upper+∑ i,(S.upper i:ℝ)*h (lower i) := by
      unfold supportScale
      rw [S.sum_normals,S.prob_upper,mul_add,←mul_assoc,mul_inv_cancel₀ (by exact_mod_cast S.Mpos.ne'),one_mul,mul_sum]
      simp_rw [S.prob_lower]
      apply congrArg (fun a:ℝ=>h S.upper+a)
      apply sum_congr rfl
      intro i _
      rw [S.upper_eq_mul_inv]
      ring
    nlinarith only [he,congrArg (fun a:ℝ=>a*S.supportScale h) hs]
  · obtain ⟨i,_,rfl⟩:=mem_image.mp hu
    rw [scalar_lower]
    unfold supportShift
    ring

#print axioms strict_normals
#print axioms prob_sum
#print axioms support_decompose
end InterceptData
end DouaiBarycentric

