module
public import InterceptBase

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix Classical
variable {D:Type*} [Fintype D] [DecidableEq D]
namespace InterceptData
variable (S:InterceptData D)

noncomputable def baryWeight (x:RV D) (i:D) : ℝ :=
  (x i+1)/(S.d i:ℝ)

theorem baryWeight_nonneg (x:RV D)
    (hx:∀ u∈S.normals,scalar (castVec u) x≤1) : ∀ i,0≤S.baryWeight x i := by
  intro i
  have hm:lower i∈S.normals:=mem_insert_of_mem (mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have h:=hx _ hm
  rw [scalar_lower] at h
  unfold baryWeight
  apply div_nonneg (by linarith)
  positivity

theorem baryWeight_sum (x:RV D)
    (hx:∀ u∈S.normals,scalar (castVec u) x≤1) : ∑ i,S.baryWeight x i≤1 := by
  have hu:=hx S.upper (mem_insert_self _ _)
  change (∑ i,(S.upper i:ℝ)*x i)≤1 at hu
  have hsum: (∑ i,(S.upper i:ℝ))+1=(S.M:ℝ):=by exact_mod_cast S.sum_upper_int
  have he:(S.M:ℝ)*(∑ i,S.baryWeight x i)=∑ i,(S.upper i:ℝ)*(x i+1) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    have hh:(S.upper i:ℝ)*(S.d i:ℝ)=(S.M:ℝ):=by exact_mod_cast S.upper_mul i
    unfold baryWeight
    rw [←hh]
    have hdi:(S.d i:ℝ)≠0:=by exact_mod_cast (S.positive i).ne'
    field_simp
  have heq:∑ i,(S.upper i:ℝ)*(x i+1)=
      (∑ i,(S.upper i:ℝ)*x i)+∑ i,(S.upper i:ℝ) := by
    simp [mul_add,sum_add_distrib]
  have hM:0<(S.M:ℝ):=by exact_mod_cast S.Mpos
  by_contra! h
  have hm:=mul_lt_mul_of_pos_left h hM
  rw [mul_one,he,heq] at hm
  linarith

noncomputable def vertexCoeff (x:RV D) (v:LV D) : ℝ :=
  if v=(base (D:=D)) then 1-∑ i,S.baryWeight x i
  else ∑ i:D,if v=S.vertex i then S.baryWeight x i else 0

theorem coeff_base (x:RV D) : S.vertexCoeff x (base (D:=D))=1-∑ i,S.baryWeight x i := by
  simp [vertexCoeff]

theorem coeff_vertex (x:RV D) (i:D) : S.vertexCoeff x (S.vertex i)=S.baryWeight x i := by
  unfold vertexCoeff
  rw [ite_eq_right (S.vertex_ne_base i)]
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    have hn:S.vertex i≠S.vertex j:=fun h=>hj (S.vertex_inj h).symm
    simp [hn]
  · simp

theorem vertices_sum_coeff (x:RV D) : ∑ v∈S.vertices,S.vertexCoeff x v=1 := by
  unfold vertices
  have hn:(base (D:=D))∉(Finset.univ.image S.vertex) := by
    intro h
    obtain ⟨j,_,hj⟩:=mem_image.mp h
    exact S.vertex_ne_base j hj
  rw [sum_insert hn,S.coeff_base,sum_image (fun _ _ _ _ h=>S.vertex_inj h)]
  simp_rw [S.coeff_vertex]
  ring

theorem vertices_rep (x:RV D) : rep S.vertices (S.vertexCoeff x)=x := by
  ext j
  unfold rep vertices
  have hn:(base (D:=D))∉(Finset.univ.image S.vertex) := by
    intro h
    obtain ⟨i,_,hi⟩:=mem_image.mp h
    exact S.vertex_ne_base i hi
  rw [sum_insert hn,S.coeff_base,sum_image (fun _ _ _ _ h=>S.vertex_inj h)]
  simp_rw [S.coeff_vertex,S.vertex_eq]
  simp only [base, Int.cast_neg, Int.cast_one]
  change (1-∑ i,S.baryWeight x i)*(-1)+(∑ i,S.baryWeight x i*(((if j=i then (S.d i:ℤ) else 0)-1:ℤ):ℝ))=x j
  push_cast
  simp_rw [mul_sub,mul_one,mul_ite,mul_zero,sum_sub_distrib]
  rw [sum_ite_eq,ite_eq_left (Finset.mem_univ j)]
  have hdi:(S.d j:ℝ)≠0:=by exact_mod_cast (S.positive j).ne'
  have hh:S.baryWeight x j*(S.d j:ℝ)=x j+1 := by
    unfold baryWeight
    exact div_mul_cancel₀ _ hdi
  rw [hh]
  ring

/-- Genuine finite integral H/V realization of the shifted
intercept simplex. -/
noncomputable def poly : ReflexiveHV D where
  vertices:=S.vertices
  normals:=S.normals
  normals_nonempty:=⟨S.upper,mem_insert_self _ _⟩
  vertex_bound:=S.vertex_bound
  hv:=by
    intro x hx
    refine ⟨S.vertexCoeff x,⟨?_,S.vertices_rep x⟩,S.vertices_sum_coeff x⟩
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · rw [S.coeff_base]
      exact sub_nonneg.mpr (S.baryWeight_sum x hx)
    · obtain ⟨i,_,rfl⟩:=mem_image.mp hv
      rw [S.coeff_vertex]
      exact S.baryWeight_nonneg x hx i

#print axioms poly
end InterceptData
end DouaiBarycentric

