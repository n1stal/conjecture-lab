module
public import BendLength

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix Classical
variable {k:Nat}

theorem heightZ_mem_pos (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {σ:Finset (L k)} (hσ:σ∈F.maxCones)
    {r:L k} (hr:r∈σ) : 0<P.heightZ r := by
  apply P.heightZ_pos
  intro h
  have hh:=F.dual_pair σ hσ r hr r hr
  rw [hray,h] at hh
  simp [dotZ] at hh

/-- The height-one cross-section of any nonzero lattice direction
is an actual point of the polytope. -/
theorem height_one_point (P:ReflexiveHV (Dim k)) {r:L k} (hr:0<P.heightZ r) :
    ∀ u∈P.normals,scalar (castVec u) (((P.heightZ r:ℝ)⁻¹) • castVec r)≤1 := by
  intro u hu
  rw [scalar_smul,←cast_dotI,←div_eq_inv_mul]
  have hp:(0:ℝ)<(P.heightZ r:ℝ) := by exact_mod_cast hr
  apply (div_le_iff₀ hp).mpr
  simp only [one_mul]
  exact_mod_cast P.dot_le_height r hu

/-- A direction in a nontrivial common wall supplies a genuine lattice
vertex on both original supporting facets via exact H/V decomposition. -/
theorem common_lattice_vertex (P:ReflexiveHV (Dim k))
    (F:Fan (L k) k) (hray:∀ r,F.ray r=r) {w:Finset (L k)} (N:WallNeighbors F w)
    (hwall:w.Nonempty) {u z:L k}
    (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) :
    ∃ p∈P.vertices,dotI u p=1 ∧ dotI z p=1 := by
  obtain ⟨r,hr⟩:=hwall
  have hp:=heightZ_mem_pos P F hray N.left_present (mem_insert_of_mem hr)
  let y:RV (Dim k):=((P.heightZ r:ℝ)⁻¹) • castVec r
  obtain ⟨c,hc,hsum⟩:=P.hv y (height_one_point P hp)
  have hsc (a:L k) (ha:P.heightZ r=dotI a r) : scalar (castVec a) y=1 := by
    dsimp [y]
    rw [scalar_smul,←cast_dotI,←ha,inv_mul_cancel₀]
    exact_mod_cast ne_of_gt hp
  have hsu:=hsc u (hu.2 r (mem_insert_of_mem hr))
  have hsz:=hsc z (hz.2 r (mem_insert_of_mem hr))
  have hpos:∃ p∈P.vertices,0<c p := by
    by_contra! hn
    have hzero:∑ p∈P.vertices,c p=0 :=
      sum_eq_zero fun p hp=>le_antisymm (hn p hp) (hc.1 p hp)
    linarith
  obtain ⟨p,hp,hcpos⟩:=hpos
  have hfu:=P.equality_support hu.1 hc (hsum.trans hsu.symm) p hp hcpos
  have hfz:=P.equality_support hz.1 hc (hsum.trans hsz.symm) p hp hcpos
  refine ⟨p,hp,?_,?_⟩
  · have h := (mem_facet.mp hfu).2
    rw [←cast_dotI] at h
    exact_mod_cast h
  · have h := (mem_facet.mp hfz).2
    rw [←cast_dotI] at h
    exact_mod_cast h

/-- On a nonzero bend wall, the primitive integer height lattice
restricts surjectively to ℤ. The witness is an actual lattice vertex
of the original ridge, expanded in the smooth wall basis. -/
theorem wall_height_primitive (P:ReflexiveHV (Dim k))
    (F:Fan (L k) k) (hray:∀ r,F.ray r=r) {w:Finset (L k)}
    (N:WallNeighbors F w) (hwall:w.Nonempty) {u z:L k}
    (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) (hne:u≠z) :
    ∃ c:L k→ℤ,∑ r∈w,c r*P.heightZ r=1 := by
  obtain ⟨p,hp,hpu,hpz⟩:=common_lattice_vertex P F hray N hwall hu hz
  let d:=F.dual (insert N.left w) N.left
  have hdiff:=normal_difference_dual P F hray N hu hz
  have hb:bend P F w N≠0 := fun h=>hne ((bend_zero_iff P F hray N hu hz).mp h)
  have hz0:dotZ d p=0 := by
    have hh:dotI (u-z) p=bend P F w N * dotZ d p := by
      unfold dotI dotZ
      rw [mul_sum]
      exact sum_congr rfl (fun i _=>by
        change (u i-z i)*p i=bend P F w N*(d i*p i)
        rw [hdiff i];ring)
    rw [dotI_sub_left,hpu,hpz,sub_self] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hb
  let c:L k→ℤ:=fun r=>dotZ (F.dual (insert N.left w) r) p
  have hrec:∀ j:Dim k,∑ r∈w,c r*r j=p j := by
    intro j
    have hh:=reconstructZ F (insert N.left w) N.left_present p j
    simp_rw [hray] at hh
    rw [sum_insert N.left_out] at hh
    change c N.left*N.left j+∑ r∈w,c r*r j=p j at hh
    have hc:c N.left=0:=hz0
    rwa [hc,zero_mul,zero_add] at hh
  refine ⟨c,?_⟩
  have hdual:dotI u p=∑ r∈w,c r*dotI u r := by
    unfold dotI
    conv_lhs=>arg 2;ext j;rw [←hrec j]
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro i _
    ring
  rw [hpu] at hdual
  have hsum:∑ r∈w,c r*P.heightZ r=∑ r∈w,c r*dotI u r :=
    sum_congr rfl (fun r hr=>by rw [hu.2 r (mem_insert_of_mem hr)])
  rw [hsum,←hdual]

#print axioms common_lattice_vertex
#print axioms wall_height_primitive
end DouaiBarycentric


