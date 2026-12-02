module
public import Height

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix Classical
variable {D:Type*} [Fintype D] [DecidableEq D]

structure InterceptData (D:Type*) [Fintype D] [DecidableEq D] where
  d:D→ℕ
  M:ℕ
  positive:∀ i,0<d i
  Mpos:0<M
  divides:∀ i,d i∣M
  sumUpper: (∑ i,M/d i)+1=M

namespace InterceptData
variable (S:InterceptData D)

def base : LV D := fun _=> -1
def vertex (i:D) : LV D := fun j=>if j=i then (S.d i:ℤ)-1 else -1
def lower (i:D) : LV D := fun j=>if j=i then -1 else 0
def upper : LV D := fun j=>(S.M/S.d j:ℤ)

noncomputable def vertices : Finset (LV D) := insert ((base (D:=D))) (univ.image S.vertex)
noncomputable def normals : Finset (LV D) := insert S.upper (univ.image lower)

theorem upper_mul (i:D) : S.upper i*(S.d i:ℤ)=S.M := by
  unfold upper
  exact_mod_cast Nat.div_mul_cancel (S.divides i)

theorem upper_pos (i:D) : 0<S.upper i := by
  have hnon:0≤S.upper i:=by unfold upper;positivity
  have hprod:=S.upper_mul i
  have hM:0<(S.M:ℤ):=by exact_mod_cast S.Mpos
  by_contra! h
  have he:S.upper i=0:=le_antisymm h hnon
  rw [he,zero_mul] at hprod
  omega

theorem sum_upper_int : (∑ i,S.upper i)+1=(S.M:ℤ) := by
  unfold upper
  exact_mod_cast S.sumUpper

theorem vertex_ne_base (i:D) : S.vertex i≠(base (D:=D)) := by
  intro h
  have he:=congrFun h i
  simp [vertex,base] at he
  have hp:=S.positive i
  omega

theorem vertex_inj : Function.Injective S.vertex := by
  intro i j h
  by_contra hne
  have he:=congrFun h i
  simp [vertex,hne] at he
  have hp:=S.positive i
  omega

omit [Fintype D] in
theorem lower_inj : Function.Injective (lower (D:=D)) := by
  intro i j h
  by_contra hne
  have he:=congrFun h i
  simp [lower,hne] at he

theorem upper_ne_lower (i:D) : S.upper≠lower i := by
  intro h
  have he:=congrFun h i
  have hp:=S.upper_pos i
  simp [lower] at he
  omega

theorem dot_lower (i:D) (x:LV D) : dotI (lower i) x= -x i := by
  simp [dotI,lower,ite_mul]

theorem scalar_lower (i:D) (x:RV D) : scalar (castVec (lower i)) x= -x i := by
  unfold scalar castVec lower
  simp [Int.cast_ite,ite_mul]

theorem dot_lower_base (i:D) : dotI (lower i) (base (D:=D))=1 := by rw [dot_lower];simp [base]

theorem dot_lower_vertex (i j:D) : dotI (lower i) (S.vertex j)≤1 := by
  rw [dot_lower]
  unfold vertex
  split <;> omega

theorem dot_upper_base : dotI S.upper (base (D:=D))=1-(S.M:ℤ) := by
  unfold dotI base
  simp only [mul_neg, mul_one,sum_neg_distrib]
  linarith [S.sum_upper_int]

theorem vertex_eq (j:D) (i:D) :
    S.vertex j i=(if i=j then (S.d j:ℤ) else 0)-1 := by
  unfold vertex
  split <;> norm_num

theorem dot_upper_vertex (j:D) : dotI S.upper (S.vertex j)=1 := by
  unfold dotI
  simp_rw [S.vertex_eq,mul_sub,mul_one,sum_sub_distrib,mul_ite,mul_zero]
  rw [sum_ite_eq',ite_eq_left (Finset.mem_univ j),S.upper_mul]
  linarith [S.sum_upper_int]

theorem vertex_bound (u:LV D) (hu:u∈S.normals) (v:LV D) (hv:v∈S.vertices) :
    scalar (castVec u) (castVec v)≤1 := by
  rw [←cast_dotI]
  rw [← Int.cast_one (R:=ℝ)]
  apply Int.cast_le.mpr
  rcases mem_insert.mp hu with rfl|hu
  · rcases mem_insert.mp hv with rfl|hv
    · rw [S.dot_upper_base]
      have h:=S.Mpos
      omega
    · obtain ⟨j,_,rfl⟩:=mem_image.mp hv
      rw [S.dot_upper_vertex]
  · obtain ⟨i,_,rfl⟩:=mem_image.mp hu
    rcases mem_insert.mp hv with rfl|hv
    · rw [dot_lower_base]
    · obtain ⟨j,_,rfl⟩:=mem_image.mp hv
      exact S.dot_lower_vertex i j

#print axioms vertex_bound
end InterceptData
end DouaiBarycentric

