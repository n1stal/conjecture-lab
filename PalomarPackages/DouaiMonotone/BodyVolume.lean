module
public import TopVolume

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
variable {k:Nat}

noncomputable def finToRVLinear (k:ℕ) : (Fin (k+2)→ℝ)→ₗ[ℝ] RV (Dim k) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (dimEquiv k).symm).toLinearMap

theorem topCells_null_inter (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {s t:Finset (L k)}
    (hs:s∈F.maxCones) (ht:t∈F.maxCones) (hne:s≠t) :
    volume (topCell P s∩topCell P t)=0 := by
  have hex:∃ r∈s,r∉t := by
    by_contra! hn
    exact hne (eq_of_subset_of_card_le hn (by rw [F.card s hs,F.card t ht]))
  obtain ⟨r,hr,hrt⟩:=hex
  let l:(Fin (k+2)→ℝ)→ₗ[ℝ] ℝ:=
    (scalarMap (castVec (F.dual s r))).comp (finToRVLinear k)
  have hl:∀ y:Fin (k+2)→ℝ,l y=dotR (F.dual s r) (finToRV y):=fun _=>rfl
  have hproper:l.ker≠⊤ := by
    intro he
    have hh:reindexR (castVec r)∈l.ker:=he.symm ▸ Submodule.mem_top
    change l (reindexR (castVec r))=0 at hh
    rw [hl,finToRV_reindex] at hh
    have hcast:castVec r=castV (F.ray r):=by rw [hray];rfl
    rw [hcast,dot_cast,F.dual_pair s hs r hr r hr] at hh
    norm_num at hh
  apply measure_mono_null _ (Measure.addHaar_submodule volume l.ker hproper)
  intro x hx
  have hxs:finToRV x∈coneS s:=hx.1.1
  have hxt:finToRV x∈coneS t:=hx.2.1
  have hcone:finToRV x∈coneS (s∩t):=(maxCone_inter F hray hs ht) ▸ ⟨hxs,hxt⟩
  obtain ⟨c,hc⟩:=hcone
  let d:L k→ℝ:=fun a=>if a∈s∩t then c a else 0
  have hd:rep s d=finToRV x:=by unfold d;rw [rep_extend _ _ inter_subset_left,hc.2]
  change l x=0
  rw [hl,←hd,rep_eq_combo F hray,F.coeff_combo hs hr]
  exact ite_eq_right (fun h=>hrt (mem_inter.mp h).2)

theorem bodyFin_eq_union (P:ReflexiveHV (Dim k)) (F:Fan (L k) k) (hray:∀ r,F.ray r=r) :
    bodyFin P=⋃ s∈F.maxCones,topCell P s := by
  ext x
  constructor
  · intro hx
    obtain ⟨s,hs,hc⟩:=fanCone_cover F hray (finToRV x)
    simp only [Set.mem_iUnion]
    exact ⟨s,hs,hc,hx⟩
  · intro hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨s,hs,hc⟩:=hx
    exact hc.2

/-- Exact full normalized lattice-body volume is the sum of the
reciprocal products on its maximal smooth fan cones. -/
theorem bodyFin_normalized_volume (P:ReflexiveHV (Dim k)) (G:MatrixFan (Dim k))
    (hG:RefinesGeneral G P.radialFan) (hu:∀ A∈G.cones,A.det.natAbs=1) :
    ((k+2).factorial:ℝ)*(volume (bodyFin P)).toReal=
      ∑ s∈(smoothMatrixFanToFan G hu).maxCones,wallWeight P s := by
  let F:=smoothMatrixFanToFan G hu
  rw [bodyFin_eq_union P F (fun _=>rfl)]
  have hdisj:(F.maxCones:Set (Finset (L k))).Pairwise
      (Function.onFun (AEDisjoint (volume:Measure (Fin (k+2)→ℝ))) (topCell P)) :=
    fun s hs t ht hn=>topCells_null_inter P F (fun _=>rfl) hs ht hn
  have hm:∀ s∈F.maxCones,NullMeasurableSet (topCell P s) volume :=
    fun s hs=>(topCell_closed P F (fun _=>rfl) hs).measurableSet.nullMeasurableSet
  rw [measure_biUnion_finset₀ hdisj hm]
  have hvol:∀ s∈F.maxCones,volume (topCell P s)=
      ENNReal.ofReal (wallWeight P s/(k+2).factorial) := by
    intro s hs
    change s∈coneSets G at hs
    obtain ⟨A,hA,rfl⟩:=mem_image.mp hs
    exact topCell_volume P G hG hu hA
  rw [ENNReal.toReal_sum (fun s hs=>by rw [hvol s hs];exact ENNReal.ofReal_ne_top),mul_sum]
  change (∑ s∈F.maxCones,((k+2).factorial:ℝ)*(volume (topCell P s)).toReal)=_
  apply sum_congr rfl
  intro s hs
  rw [hvol s hs]
  have hn:0≤wallWeight P s:=prod_nonneg (fun r hr=>inv_nonneg.mpr (by
    exact_mod_cast (heightZ_mem_pos P F (fun _=>rfl) hs hr).le))
  rw [ENNReal.toReal_ofReal (div_nonneg hn (by positivity))]
  have hpos:0<((k+2).factorial:ℝ):=by exact_mod_cast Nat.factorial_pos (k+2)
  field_simp

#print axioms topCell_volume
#print axioms bodyFin_normalized_volume
end DouaiBarycentric


