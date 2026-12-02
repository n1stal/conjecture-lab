module
public import SupportBM
public import ReflexiveFan

@[expose] public section

open Set Finset MeasureTheory DouaiBarycentric DouaiStellar
namespace DouaiSharp
def bodyOn {n:ℕ} (A:Finset (Fin n→ℤ)) : Set (Fin n→ℝ) :=
  {x|∀u∈A, dotProduct (castVec u) x≤1}
theorem bodyOn_anti {n:ℕ} {A B:Finset (Fin n→ℤ)} (h:A⊆B):bodyOn B⊆bodyOn A:=
  fun _ hx u hu=>hx u (h hu)
theorem bodyOn_as_support {n:ℕ} (A:Finset (Fin n→ℤ)) :
    bodyOn A=supportBody (fun u:{x//x∈A}=>castVec u.1) (fun _=>1):=by
  ext x; change (∀u∈A,dotProduct (castVec u) x≤1) ↔ ∀u:{u//u∈A}, dotProduct (castVec u.1) x≤1
  simp
/-- Extract genuine facets from an arbitrary H presentation. A fractional
point lies on each retained facet and strictly satisfies every other one. -/
theorem prune_normals {n:ℕ} (A:Finset (Fin n→ℤ)) :
    ∃ B:Finset (Fin n→ℤ), B⊆A ∧ bodyOn B=bodyOn A ∧
      ∀u∈B,∃x:Fin n→ℝ,dotProduct (castVec u) x=1 ∧
        ∀v∈B,v≠u→dotProduct (castVec v) x<1 := by
  classical
  let C:=A.powerset.filter (fun B=>bodyOn B=bodyOn A)
  have hc:A∈C:=mem_filter.mpr ⟨mem_powerset.mpr (subset_refl _),rfl⟩
  obtain ⟨B,hB,hm⟩:=C.exists_min_image card ⟨A,hc⟩
  obtain ⟨hsub,he⟩:=mem_filter.mp hB
  refine ⟨B,mem_powerset.mp hsub,he,?_⟩
  intro u hu
  have neq:bodyOn (B.erase u) ≠ bodyOn B:=by
    intro eq
    have mem:B.erase u∈C:=mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hsub)),eq.trans he⟩
    exact (not_le_of_gt (card_erase_lt_of_mem hu)) (hm _ mem)
  have ex:∃x∈bodyOn (B.erase u),x∉bodyOn B:=by
    by_contra! h
    exact neq (Subset.antisymm h (bodyOn_anti (erase_subset _ _)))
  obtain ⟨x,hx,hn⟩:=ex
  have hgt:1<dotProduct (castVec u) x:=by
    by_contra! hh;apply hn;intro v hv;by_cases eq:v=u
    · simpa [eq] using hh
    · exact hx _ (mem_erase.mpr ⟨eq,hv⟩)
  let d:=dotProduct (castVec u) x
  have hp:0<d:=lt_trans zero_lt_one hgt
  refine ⟨d⁻¹ • x,?_,?_⟩
  · rw [dotProduct_smul,smul_eq_mul];exact inv_mul_cancel₀ hp.ne'
  · intro v hv hne;rw [dotProduct_smul,smul_eq_mul,←div_eq_inv_mul,(div_lt_iff₀ hp),one_mul]
    exact lt_of_le_of_lt (hx v (mem_erase.mpr ⟨hne,hv⟩)) hgt

theorem hv_compact {n:ℕ} (P:ReflexiveHV (Fin n)) :
    IsCompact (bodyOn P.normals):=by
  let R:=fun i:Fin n=>∑v∈P.vertices,|(v i:ℝ)|
  have hcl:IsClosed (bodyOn P.normals):=by rw [bodyOn_as_support];apply support_closed
  apply (isCompact_Icc (a:=fun i=> - R i) (b:=R)).of_isClosed_subset hcl
  intro x hx
  constructor
  · intro i;exact (abs_le.mp (P.coordinate_bound hx i)).1
  · intro i;exact (abs_le.mp (P.coordinate_bound hx i)).2

/-- Three distinct exposed normals cannot be collinear, even if the
corresponding facets meet only at a singular vertex (or never meet). -/
theorem exposed_no_three_collinear {n:ℕ} (B:Finset (Fin n→ℤ))
    (hB:∀u∈B,∃x:Fin n→ℝ,dotProduct (castVec u) x=1 ∧ ∀v∈B,v≠u→dotProduct (castVec v) x<1)
    {u v z:Fin n→ℤ} (hu:u∈B) (hv:v∈B) (hz:z∈B) (huv:u≠v) (hzu:z≠u) (hzv:z≠v)
    (a:ℝ) : castVec z≠a • castVec u + (1-a) • castVec v :=by
  intro eq
  obtain ⟨x,hx,hxs⟩:=hB u hu
  obtain ⟨y,hy,hys⟩:=hB v hv
  obtain ⟨w,hw,hws⟩:=hB z hz
  have E:∀t:Fin n→ℝ,dotProduct (castVec z) t =
    a*dotProduct (castVec u) t+(1-a)*dotProduct (castVec v) t:=by
    intro t;rw [eq,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
  have lt1:a<1:=by
    by_contra! h
    have V:=hxs v hv huv.symm
    have Z:=hxs z hz hzu
    rw [E,hx] at Z
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr V.le)]
  have gt0:0<a:=by
    by_contra! h
    have U:=hys u hu huv
    have Z:=hys z hz hzv
    rw [E,hy] at Z
    nlinarith [mul_nonneg (neg_nonneg.mpr h) (sub_nonneg.mpr U.le)]
  have U:=hws u hu hzu.symm
  have V:=hws v hv hzv.symm
  have ED:=E w;rw [hw] at ED
  nlinarith [mul_pos gt0 (sub_pos.mpr U),mul_pos (sub_pos.mpr lt1) (sub_pos.mpr V)]

/-- Any nonempty joint facet slice already contains an original integral
vertex, including slices of codimension larger than two. -/
theorem common_lattice_vertex {n:ℕ} (P:ReflexiveHV (Fin n)) {u v:Fin n→ℤ}
    (hu:u∈P.normals) (hv:v∈P.normals) {x:Fin n→ℝ} (hx:x∈bodyOn P.normals)
    (ut:dotProduct (castVec u) x=1) (vt:dotProduct (castVec v) x=1):
    ∃w∈P.vertices,dotProduct u w=1 ∧ dotProduct v w=1:=by
  obtain ⟨c,hc,one⟩:=P.hv x hx
  have pos:∃w∈P.vertices,0<c w:=by
    by_contra! H
    have hzero:∑w∈P.vertices,c w=0:=sum_eq_zero (fun w hw=>le_antisymm (H w hw) (hc.1 w hw))
    linarith
  obtain ⟨w,hw,hpos⟩:=pos
  have U:=P.equality_support hu hc (one.trans ut.symm) w hw hpos
  have V:=P.equality_support hv hc (one.trans vt.symm) w hw hpos
  refine ⟨w,hw,?_,?_⟩
  · have H:∑i,(u i:ℝ)*(w i:ℝ)=1:=(mem_facet.mp U).2
    exact_mod_cast H
  · have H:∑i,(v i:ℝ)*(w i:ℝ)=1:=(mem_facet.mp V).2
    exact_mod_cast H

/-- If two lattice facets have no common lattice vertex then the sum of
their two support functionals is at most one throughout the polytope.
This integer margin is uniform over all dimensions. -/
theorem separated_facets_bound {n:ℕ} (P:ReflexiveHV (Fin n)) {u v:Fin n→ℤ}
    (hu:u∈P.normals) (hv:v∈P.normals)
    (hno:¬∃w∈P.vertices,dotProduct u w=1 ∧ dotProduct v w=1)
    {x:Fin n→ℝ} (hx:x∈bodyOn P.normals) :
    dotProduct (castVec u) x + dotProduct (castVec v) x≤1 :=by
  obtain ⟨c,hc,one⟩:=P.hv x hx
  have B:∀w∈P.vertices,dotProduct (castVec u) (castVec w)+dotProduct (castVec v) (castVec w)≤1:=by
    intro w hw
    have ureal:∑i,(u i:ℝ)*(w i:ℝ)≤1:=P.vertex_bound u hu w hw
    have hu':dotProduct u w≤1:=by change ∑i,u i*w i≤1;exact_mod_cast ureal
    have vreal:∑i,(v i:ℝ)*(w i:ℝ)≤1:=P.vertex_bound v hv w hw
    have hv':dotProduct v w≤1:=by change ∑i,v i*w i≤1;exact_mod_cast vreal
    have nz:¬(dotProduct u w=1 ∧dotProduct v w=1):=fun h=>hno ⟨w,hw,h⟩
    have hz:dotProduct u w+dotProduct v w≤1:=by omega
    change (∑i,(u i:ℝ)*(w i:ℝ))+(∑i,(v i:ℝ)*(w i:ℝ))≤1
    change (∑i,u i*w i)+(∑i,v i*w i)≤1 at hz
    exact_mod_cast hz
  change scalar (castVec u) x+scalar (castVec v) x≤1
  rw [←hc.2,scalar_rep,scalar_rep,←sum_add_distrib,←one]
  apply sum_le_sum;intro w hw
  change c w*dotProduct (castVec u) (castVec w)+c w*dotProduct (castVec v) (castVec w)≤c w
  rw [←mul_add];exact (mul_le_mul_of_nonneg_left (B w hw) (hc.1 w hw)).trans (by simp)

/-- Stability under simultaneous perturbation of *every* support.
If all heights are at most 5/4, two disjoint facets' slabs above 3/4
are still disjoint. Thus an empty ridge contributes zero mixed derivative
on a neighbourhood, not merely at the base height. -/
theorem separated_facet_slabs {n:ℕ} (P:ReflexiveHV (Fin n)) (A:Finset (Fin n→ℤ))
    (same:bodyOn A=bodyOn P.normals) {u v:Fin n→ℤ}
    (hu:u∈P.normals) (hv:v∈P.normals)
    (hno:¬∃w∈P.vertices,dotProduct u w=1 ∧ dotProduct v w=1)
    {x:Fin n→ℝ} (hx:∀z∈A,dotProduct (castVec z) x≤5/4):
    ¬(3/4≤dotProduct (castVec u) x ∧ 3/4≤dotProduct (castVec v) x):=by
  intro ⟨huLower,hvLower⟩
  have H:(4/5:ℝ) •x∈bodyOn A:=by
    intro i hi;rw [dotProduct_smul,smul_eq_mul];linarith [hx i hi]
  rw [same] at H
  have hh:=separated_facets_bound P hu hv hno H
  rw [dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hh
  linarith
end DouaiSharp
#print axioms DouaiSharp.separated_facet_slabs
#print axioms DouaiSharp.exposed_no_three_collinear
#print axioms DouaiSharp.common_lattice_vertex
#print axioms DouaiSharp.prune_normals
#print axioms DouaiSharp.hv_compact
