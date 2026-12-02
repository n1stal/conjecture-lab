module
public import ActualEhrhartJet
public import ActualFanJet

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Polynomial
open scoped BigOperators
variable {k : ℕ}

noncomputable def facesOfFan (F:Fan (L k) k) : Finset (Finset (L k)) :=
  F.maxCones.biUnion fun s=>s.powerset

theorem mem_facesOfFan (F:Fan (L k) k) (s:Finset (L k)) :
    s∈facesOfFan F↔∃ t∈F.maxCones,s⊆t := by
  classical
  simp [facesOfFan]

theorem facesOfFan_top (F:Fan (L k) k) :
    (facesOfFan F).filter (fun s=>s.card=k+2)=F.maxCones := by
  classical
  ext s
  simp only [mem_filter,mem_facesOfFan]
  constructor
  · rintro ⟨⟨t,ht,hsub⟩,hc⟩
    have he:s=t:=eq_of_subset_of_card_le hsub (by rw [F.card _ ht,hc])
    exact he.symm ▸ ht
  · intro hs
    exact ⟨⟨s,hs,subset_rfl⟩,F.card s hs⟩

theorem facesOfFan_card_le (F:Fan (L k) k) {s:Finset (L k)} (hs:s∈facesOfFan F) :
    s.card≤k+2 := by
  obtain ⟨t,ht,hsub⟩ := (mem_facesOfFan F s).mp hs
  exact (card_le_card hsub).trans (le_of_eq (F.card t ht))

/-- Terms with face codimension at least three have zero quadratic jet;
the surviving three strata are exactly the top cones, walls and ridges. -/
theorem allFaceJet_split (F:Fan (L k) k) (b:L k→ℕ) :
    Douai.JetEq (Douai.allFaceJet (facesOfFan F) (k+2) b)
      (Douai.fanJet (fun s:↥F.maxCones=>s.val)
        (fun t:↥(walls F)=>t.val) (fun r:↥(ridges F)=>r.val) b) := by
  classical
  unfold Douai.allFaceJet Douai.fanJet
  have ht : (∑ s:↥F.maxCones,Douai.coneJet s.val b)=
      ∑ s∈F.maxCones,Douai.coneJet s b := by
    rw [Finset.univ_eq_attach]
    exact sum_attach F.maxCones (fun s=>Douai.coneJet s b)
  have hw : (∑ s:↥(walls F),Douai.coneJet s.val b)=
      ∑ s∈walls F,Douai.coneJet s b := by
    rw [Finset.univ_eq_attach]
    exact sum_attach (walls F) (fun s=>Douai.coneJet s b)
  have hr : (∑ s:↥(ridges F),Douai.coneJet s.val b)=
      ∑ s∈ridges F,Douai.coneJet s b := by
    rw [Finset.univ_eq_attach]
    exact sum_attach (ridges F) (fun s=>Douai.coneJet s b)
  rw [ht,hw,hr,←facesOfFan_top,show walls F=(facesOfFan F).filter (fun s=>s.card=k+1) by rfl,
    show ridges F=(facesOfFan F).filter (fun s=>s.card=k) by rfl]
  rw [mul_sum,mul_sum,sum_filter,sum_filter,sum_filter,←sum_add_distrib,←sum_add_distrib]
  apply Douai.jet_sum
  intro s hs
  have hsc := facesOfFan_card_le F hs
  intro j hj
  by_cases htop:s.card=k+2
  · simp [htop]
  · by_cases hwall:s.card=k+1
    · simp [hwall,show k+2-(k+1)=1 by omega]
    · by_cases hridge:s.card=k
      · simp [hridge,show k+2-k=2 by omega]
      · simp [htop,hwall,hridge,coeff_X_pow_mul',show ¬k+2-s.card≤j by omega]

theorem smoothFaces_eq_facesOfFan (G:MatrixFan (Dim k))
    (hu:∀ A∈G.cones,A.det.natAbs=1) :
    smoothFaces G=facesOfFan (smoothMatrixFanToFan G hu) := by
  classical
  ext f
  rw [mem_smoothFaces,mem_facesOfFan]
  constructor
  · rintro ⟨A,hA,hf⟩
    exact ⟨rays A,mem_image.mpr ⟨A,hA,rfl⟩,hf⟩
  · rintro ⟨t,ht,hf⟩
    obtain ⟨A,hA,rfl⟩ := mem_image.mp (show t∈coneSets G from ht)
    exact ⟨A,hA,hf⟩

theorem heightSafe_allRays (P:ReflexiveHV (Dim k)) (G:MatrixFan (Dim k)) :
    ∀ i∈allRays G,heightSafe P i=P.height i := by
  intro i hi
  unfold heightSafe
  exact max_eq_right (P.ray_height_pos G ⟨i,hi⟩)

theorem ehrhartNumerator_actualFanJet (P:ReflexiveHV (Dim k)) {H:ℤ[X]}
    (hH:IsEhrhartNumerator P H) (G:MatrixFan (Dim k))
    (hG:RefinesGeneral G P.radialFan) (hu:∀ A∈G.cones,A.det.natAbs=1) :
    Douai.JetEq ((H.map (Int.castRingHom ℚ)).comp (1-X))
      (actualFanJet P (smoothMatrixFanToFan G hu)) := by
  classical
  have h:=ehrhartNumerator_allFaceJet P hH G hG hu (heightSafe P) (heightSafe_allRays P G)
  have hc:Fintype.card (Dim k)=k+2 := by simp [Dim,DouaiStar.Coord,Fintype.card_sum]
  rw [smoothFaces_eq_facesOfFan G hu,hc] at h
  exact Douai.jet_trans h (allFaceJet_split _ _)

#print axioms ehrhartNumerator_actualFanJet
end DouaiBarycentric

