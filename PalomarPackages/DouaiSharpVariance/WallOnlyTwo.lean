module
public import RidgePrimitive

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix Classical
variable {k:Nat}

/-- Actual facet irredundancy: at some real point this normal is
the unique active constraint. This is implied by minimal H data. -/
def FacetStrict (P:ReflexiveHV (Dim k)) (u:L k) : Prop :=
  ∃ y:RV (Dim k),scalar (castVec u) y=1 ∧
    ∀ z∈P.normals,z≠u→scalar (castVec z) y<1

/-- Equality of two linear forms on all wall rays forces their
difference to be the outer dual-coordinate multiple. -/
theorem wall_annihilator (F:Fan (L k) k) (hray:∀ r,F.ray r=r)
    {w:Finset (L k)} (N:WallNeighbors F w) (u v:L k)
    (h:∀ r∈w,dotI u r=dotI v r) :
    ∀ i:Dim k,u i-v i=dotI (u-v) N.left * F.dual (insert N.left w) N.left i := by
  intro i
  let e:L k:=fun j=>if j=i then 1 else 0
  have hrec : ∀ j:Dim k,∑ r∈insert N.left w,dotZ (F.dual (insert N.left w) r) e*r j=e j := by
    intro j
    simpa [hray] using reconstructZ F _ N.left_present e j
  have he:dotI (u-v) e=u i-v i := by simp [dotI,e,mul_ite]
  rw [←he]
  unfold dotI
  conv_lhs => arg 2; ext j; rw [←hrec j]
  simp_rw [mul_sum]
  rw [sum_comm]
  have hs:∑ r∈insert N.left w,∑ j:Dim k, (u-v) j*(dotZ (F.dual (insert N.left w) r) e*r j)=
      ∑ r∈insert N.left w,dotZ (F.dual (insert N.left w) r) e*dotI (u-v) r := by
    apply sum_congr rfl
    intro r _
    unfold dotI
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [hs,sum_insert N.left_out]
  have hz0:∑ r∈w,dotZ (F.dual (insert N.left w) r) e*dotI (u-v) r=0 := by
    apply sum_eq_zero
    intro r hr
    rw [dotI_sub_left,h r hr,sub_self,mul_zero]
  rw [hz0,add_zero]
  have hdual:dotZ (F.dual (insert N.left w) N.left) e=F.dual (insert N.left w) N.left i := by
    simp [dotZ,e,mul_ite]
  rw [hdual,mul_comm]
  rfl

/-- Every wall in the relative interior of the original codim-two
ridge has precisely two active irredundant support normals. -/
theorem wall_only_two_normals (P:ReflexiveHV (Dim k))
    (F:Fan (L k) k) (hray:∀ r,F.ray r=r) {w:Finset (L k)}
    (N:WallNeighbors F w) {u z v:L k}
    (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) (hne:u≠z)
    (hv:v∈P.normals) (hvs:FacetStrict P v)
    (hw:∀ r∈w,dotI v r=P.heightZ r) :
    v=u ∨ v=z := by
  let d:=F.dual (insert N.left w) N.left
  let q:=bend P F w N
  let t:=dotI (u-v) N.left
  have hq:0<q := lt_of_le_of_ne (bend_nonneg P F hray N hu hz)
    (Ne.symm (fun h=>hne ((bend_zero_iff P F hray N hu hz).mp h)))
  have ht:0≤t := by
    dsimp [t]
    rw [dotI_sub_left,←hu.2 N.left (mem_insert_self _ _)]
    exact sub_nonneg.mpr (P.dot_le_height N.left hv)
  have hdiff:∀ i:Dim k,u i-v i=t*d i :=
    wall_annihilator F hray N u v (fun r hr=>by rw [←hu.2 r (mem_insert_of_mem hr),hw r hr])
  have hdifz:∀ i:Dim k,u i-z i=q*d i:=normal_difference_dual P F hray N hu hz
  have hright:dotI d N.right= -1 := by
    have hh:=wall_opposite F w N.left N.right N.left_out N.right_out N.distinct N.left_present N.right_present
    change dotZ d (F.ray N.right) = -1 at hh
    rwa [hray] at hh
  have hrvent:dotI (v-z) N.right=(q-t)*dotI d N.right := by
    unfold dotI
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    have he:v i-z i=(q-t)*d i := by
      linarith only [hdiff i,hdifz i]
    change (v i-z i)*N.right i=(q-t)*(d i*N.right i)
    rw [he]
    ring
  rw [hright,dotI_sub_left,←hz.2 N.right (mem_insert_self _ _)] at hrvent
  have htq:t≤q := by
    linarith [P.dot_le_height N.right hv]
  by_cases he:t=0
  · left
    funext i
    have hh:=hdiff i
    rw [he,zero_mul] at hh
    linarith
  by_cases heq:t=q
  · right
    funext i
    have hh:=hdiff i
    rw [heq] at hh
    linarith only [hh,hdifz i]
  by_contra! hn
  obtain ⟨y,hy,hys⟩:=hvs
  have hu' := hys u hu.1 hn.1.symm
  have hz' := hys z hz.1 hn.2.symm
  have hrel: (q:ℝ)*scalar (castVec v) y = (q-t:ℤ) * scalar (castVec u) y + (t:ℝ)*scalar (castVec z) y := by
    unfold scalar
    simp only [castVec,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have he:(q:ℤ)*v i=(q-t)*u i+t*z i := by
      have hh:=hdiff i
      have hj:=hdifz i
      nlinarith only [congrArg (fun a:ℤ=>q*a) hh,congrArg (fun a:ℤ=>t*a) hj]
    have hreal : (q:ℝ)*(v i:ℝ)=((q:ℝ)-(t:ℝ))*(u i:ℝ)+(t:ℝ)*(z i:ℝ) := by exact_mod_cast he
    push_cast
    nlinarith only [congrArg (fun a:ℝ=>a*y i) hreal]
  rw [hy,mul_one] at hrel
  have htp:0<(t:ℝ) := by exact_mod_cast lt_of_le_of_ne ht (Ne.symm he)
  have htqp:0<(q:ℝ)-(t:ℝ) := by exact_mod_cast sub_pos.mpr (lt_of_le_of_ne htq heq)
  push_cast at hrel
  nlinarith only [mul_lt_mul_of_pos_left hu' htqp,mul_lt_mul_of_pos_left hz' htp,hrel]

#print axioms wall_annihilator
#print axioms wall_only_two_normals
end DouaiBarycentric


