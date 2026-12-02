module
public import AnalyticRidgeSum

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical Polynomial
variable {k:Nat}

def normalBody (A:Finset (L k)) : Set (RV (Dim k)) :=
  {x|∀ u∈A,scalar (castVec u) x≤1}

theorem normalBody_anti {A B:Finset (L k)} (h:A⊆B) :
    normalBody B⊆normalBody A := fun _ hx u hu=>hx u (h hu)

/-- Prune the actual finite H/V normal set to an irredundant set
preserving the entire polytope. H/V bounds rule out empty new normals. -/
theorem exists_irredundant (P:ReflexiveHV (Dim k)) :
    ∃ Q:ReflexiveHV (Dim k),Q.vertices=P.vertices∧Q.normals⊆P.normals∧
      polyBody Q=polyBody P∧∀ u∈Q.normals,FacetStrict Q u := by
  let C:=P.normals.powerset.filter (fun A=>normalBody A=normalBody P.normals)
  have hC:P.normals∈C:=mem_filter.mpr ⟨mem_powerset.mpr (Finset.Subset.refl _),rfl⟩
  obtain ⟨B,hB,hmin⟩:=C.exists_min_image card ⟨P.normals,hC⟩
  obtain ⟨hsub,he⟩:=mem_filter.mp hB
  have hBsub:B⊆P.normals:=mem_powerset.mp hsub
  have hn:B.Nonempty := by
    by_contra! h
    have hB0:B=∅:=h
    have hbody:normalBody P.normals=Set.univ := by rw [←he,hB0];ext x;simp [normalBody]
    let i:Dim k:=.inr false
    let T:ℝ:=∑ v∈P.vertices,|(v i:ℝ)|
    have hT:0≤T:=sum_nonneg fun _ _=>abs_nonneg _
    let x:RV (Dim k):=fun _=>T+1
    have hx:x∈normalBody P.normals:=hbody.symm ▸ Set.mem_univ _
    have hh:=P.coordinate_bound hx i
    change |T+1|≤T at hh
    rw [abs_of_nonneg (by linarith : 0≤T+1)] at hh
    linarith
  let Q:ReflexiveHV (Dim k):=
    {vertices:=P.vertices,normals:=B,normals_nonempty:=hn,
      vertex_bound:=fun u hu=>P.vertex_bound u (hBsub hu),
      hv:=fun x hx=>P.hv x (show x∈normalBody P.normals from he ▸ hx)}
  refine ⟨Q,rfl,hBsub,he,?_⟩
  intro u hu
  change u∈B at hu
  have hneq:normalBody (B.erase u)≠normalBody B := by
    intro h
    have hm:B.erase u∈C :=
      mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hBsub),h.trans he⟩
    exact (not_le_of_gt (card_erase_lt_of_mem hu)) (hmin _ hm)
  have hex:∃ x∈normalBody (B.erase u),x∉normalBody B := by
    by_contra! h
    exact hneq (Set.Subset.antisymm h (normalBody_anti (erase_subset _ _)))
  obtain ⟨x,hx,hnot⟩:=hex
  have hgt:1<scalar (castVec u) x := by
    by_contra! hh
    apply hnot
    intro v hv
    by_cases he:v=u
    · simpa [he] using hh
    · exact hx v (mem_erase.mpr ⟨he,hv⟩)
  let t:=scalar (castVec u) x
  have ht:0<t:=lt_trans zero_lt_one hgt
  refine ⟨t⁻¹ • x,?_,?_⟩
  · rw [scalar_smul]
    exact inv_mul_cancel₀ ht.ne'
  · intro v hv hne
    rw [scalar_smul,←div_eq_inv_mul,(div_lt_iff₀ ht),one_mul]
    exact lt_of_le_of_lt (hx v (mem_erase.mpr ⟨hne,hv⟩)) hgt

/-- Equal actual H/V bodies have equal lattice heights, regardless
of redundant normal choices. -/
theorem sameBody_heightZ (P Q:ReflexiveHV (Dim k)) (h:polyBody P=polyBody Q)
    (x:L k) : P.heightZ x=Q.heightZ x := by
  by_cases hx:x=0
  · subst x
    rw [P.heightZ_zero,Q.heightZ_zero]
  have hp:=P.heightZ_pos hx
  have hq:=Q.heightZ_pos hx
  have one (A B:ReflexiveHV (Dim k)) (hAB:polyBody A=polyBody B) (ht:0<B.heightZ x) :
      A.heightZ x≤B.heightZ x := by
    have hb:((B.heightZ x:ℝ)⁻¹) • castVec x∈polyBody B:=height_one_point B ht
    have ha:((B.heightZ x:ℝ)⁻¹) • castVec x∈polyBody A:=hAB.symm ▸ hb
    apply (A.heightZ_le x).mpr
    intro u hu
    have hh:=ha u hu
    rw [scalar_smul,←cast_dotI,←div_eq_inv_mul] at hh
    have hpos:0<(B.heightZ x:ℝ):=by exact_mod_cast ht
    have he:((dotI u x):ℝ)≤(B.heightZ x:ℝ):=by
      simpa using (div_le_iff₀ hpos).mp hh
    exact_mod_cast he
  exact le_antisymm (one P Q h hq) (one Q P h.symm hp)

theorem sameBody_height (P Q:ReflexiveHV (Dim k)) (h:polyBody P=polyBody Q) (x:L k) :
    P.height x=Q.height x := by
  unfold ReflexiveHV.height
  rw [sameBody_heightZ P Q h x]

theorem sameBody_dilateCount (P Q:ReflexiveHV (Dim k)) (h:polyBody P=polyBody Q)
    (j:ℕ) : P.dilateCount j=Q.dilateCount j := by
  unfold ReflexiveHV.dilateCount
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun x=>by rw [sameBody_height P Q h x])

theorem sameBody_ehrhart (P Q:ReflexiveHV (Dim k)) (h:polyBody P=polyBody Q)
    {H:ℤ[X]} (hH:IsEhrhartNumerator P H) : IsEhrhartNumerator Q H := by
  intro j
  rw [hH j]
  unfold dilatePoly
  simp_rw [sameBody_dilateCount P Q h]

#print axioms exists_irredundant
#print axioms sameBody_ehrhart
end DouaiBarycentric


