module
public import EhrhartFormula
public import Mathlib.Algebra.GCDMonoid.Finset

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix Classical

variable {k:Nat}
abbrev L (k:Nat) := LV (Dim k)

def NormalProfile (P:ReflexiveHV (Dim k)) (σ:Finset (L k)) (u:L k) : Prop :=
  u∈P.normals ∧ ∀ r∈σ,P.heightZ r=dotI u r

theorem ReflexiveHV.normalProfile_exists (P:ReflexiveHV (Dim k))
    (G:MatrixFan (Dim k)) (hG:RefinesGeneral G P.radialFan)
    (hu:∀ A∈G.cones,A.det.natAbs=1)
    {σ:Finset (L k)} (hσ:σ∈(smoothMatrixFanToFan G hu).maxCones) :
    ∃ u,NormalProfile P σ u := by
  change σ∈coneSets G at hσ
  obtain ⟨A,hA,rfl⟩:=mem_image.mp hσ
  obtain ⟨u,hu,h⟩:=P.refined_cone_normal G hG hA
  refine ⟨u,hu,?_⟩
  intro r hr
  obtain ⟨j,_,rfl⟩:=mem_image.mp hr
  apply P.heightZ_eq_normal hu
  rw [←basis_rep A j]
  exact h _ (by intro i;split<;>norm_num)

noncomputable def bend (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (w:Finset (L k)) (N:WallNeighbors F w) : ℤ :=
  P.heightZ N.left+P.heightZ N.right-∑ r∈w,wallCoefficient F w r*P.heightZ r

theorem dotI_sub_left {D:Type*} [Fintype D] (u v x:LV D) :
    dotI (u-v) x=dotI u x-dotI v x := by
  unfold dotI
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp [sub_mul]

/-- Geometric bending across a smooth wall: the difference of two
actual support normals evaluated on the opposite primitive ray. -/
theorem bend_eq_dot (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {w:Finset (L k)} (N:WallNeighbors F w)
    {u z:L k}
    (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) :
    bend P F w N=dotI (u-z) N.left := by
  have hrel : dotI z N.left + dotI z N.right =
      ∑ r∈w,wallCoefficient F w r*dotI z r := by
    unfold dotI
    rw [←sum_add_distrib]
    simp_rw [←mul_add]
    have he : ∀ i:Dim k,N.left i+N.right i=∑ r∈w,wallCoefficient F w r*r i := by
      intro i
      simpa [hray] using wallCoefficient_spec N i
    simp_rw [he,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro i _
    ring
  unfold bend
  rw [hu.2 N.left (mem_insert_self _ _),hz.2 N.right (mem_insert_self _ _)]
  have hs:∑ r∈w,wallCoefficient F w r*P.heightZ r=
      ∑ r∈w,wallCoefficient F w r*dotI z r := by
    exact sum_congr rfl (fun r hr=>by rw [hz.2 r (mem_insert_of_mem hr)])
  rw [hs,←hrel,dotI_sub_left]
  ring

theorem bend_nonneg (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {w:Finset (L k)} (N:WallNeighbors F w)
    {u z:L k} (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) :
    0≤bend P F w N := by
  rw [bend_eq_dot P F hray N hu hz,dotI_sub_left]
  have hle:=P.dot_le_height N.left hz.1
  rw [hu.2 N.left (mem_insert_self _ _)] at hle
  exact sub_nonneg.mpr hle

/-- The normal difference is the bend times the primitive integer
dual vector of the outer ray; the proof uses actual unimodular basis
reconstruction and does not assume primitive quotient directions. -/
theorem normal_difference_dual (P:ReflexiveHV (Dim k))
    (F:Fan (L k) k) (hray:∀ r,F.ray r=r) {w:Finset (L k)}
    (N:WallNeighbors F w) {u z:L k}
    (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) :
    ∀ i:Dim k,u i-z i=bend P F w N * F.dual (insert N.left w) N.left i := by
  intro i
  let e:L k:=fun j=>if j=i then 1 else 0
  have hrec : ∀ j:Dim k,∑ r∈insert N.left w,dotZ (F.dual (insert N.left w) r) e*r j=e j := by
    intro j
    simpa [hray] using reconstructZ F _ N.left_present e j
  have he:dotI (u-z) e=u i-z i := by simp [dotI,e,mul_ite]
  rw [←he]
  unfold dotI
  conv_lhs => arg 2; ext j; rw [←hrec j]
  simp_rw [mul_sum]
  rw [sum_comm]
  have hs:∑ r∈insert N.left w,∑ j:Dim k, (u-z) j*(dotZ (F.dual (insert N.left w) r) e*r j)=
      ∑ r∈insert N.left w,dotZ (F.dual (insert N.left w) r) e*dotI (u-z) r := by
    apply sum_congr rfl
    intro r _
    unfold dotI
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [hs,sum_insert N.left_out]
  have hz0:∑ r∈w,dotZ (F.dual (insert N.left w) r) e*dotI (u-z) r=0 := by
    apply sum_eq_zero
    intro r hr
    rw [dotI_sub_left,←hu.2 r (mem_insert_of_mem hr),←hz.2 r (mem_insert_of_mem hr),sub_self,mul_zero]
  rw [hz0,add_zero,←bend_eq_dot P F hray N hu hz]
  have hdual:dotZ (F.dual (insert N.left w) N.left) e=F.dual (insert N.left w) N.left i := by
    simp [dotZ,e,mul_ite]
  rw [hdual,mul_comm]

theorem bend_zero_iff (P:ReflexiveHV (Dim k))
    (F:Fan (L k) k) (hray:∀ r,F.ray r=r) {w:Finset (L k)}
    (N:WallNeighbors F w) {u z:L k}
    (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) :
    bend P F w N=0 ↔ u=z := by
  constructor
  · intro hb
    funext i
    have h:=normal_difference_dual P F hray N hu hz i
    rw [hb,zero_mul] at h
    exact sub_eq_zero.mp h
  · intro he
    rw [bend_eq_dot P F hray N hu hz,he,sub_self]
    simp [dotI]

#print axioms bend_eq_dot
#print axioms normal_difference_dual
#print axioms bend_zero_iff
end DouaiBarycentric


