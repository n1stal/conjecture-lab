module
public import Enum
public import Dimension
public import Connected
@[expose] public section
open Finset Polynomial
namespace FSPrefix
variable {κ:Type} [Fintype κ] [DecidableEq κ] {a:κ→ℕ}

theorem singleDim (D:SingleData a):specDim (singleSpec D)=∑ i:{i:κ // i≠D.1},((D.2 i).val.card-1) :=by
  classical
  unfold specDim
  have hc:(singleSpec D).T.card=1:=by change ({D.1}:Finset κ).card=1; simp
  rw [hc,ite_eq_right (by decide : ¬2≤1),add_zero]
  have hsum:(∑ i,((singleSpec D).S i).card)=∑ i:{i:κ // i≠D.1},(D.2 i).val.card :=by
    rw [←sum_erase_add _ _ (mem_univ D.1)]
    have hz:(singleSpec D).S D.1=∅:=by simp [singleSpec]
    rw [hz,card_empty,add_zero]
    rw [Finset.sum_subtype (p:=fun i:κ=>i≠D.1) (univ.erase D.1) (fun i=>by simp) (fun i=>((singleSpec D).S i).card)]
    apply sum_congr rfl
    intro i _
    change (if h:i.val≠D.1 then (D.2 ⟨i.val,h⟩).val else (∅:Finset (Fin (a i.val)))).card=_
    rw [dite_eq_left i.property]
  rw [hsum]
  have hcard:Fintype.card {i:κ // i≠D.1}=Fintype.card κ-1:=by
    rw [Fintype.card_subtype]
    have h:(univ.filter (fun i:κ=>i≠D.1))=univ.erase D.1:=by ext i; simp
    rw [h,card_erase_of_mem (mem_univ _),card_univ]
  rw [Finset.sum_tsub_distrib univ (fun i _=> (D.2 i).property.card_pos)]
  simp [hcard]

omit [DecidableEq κ] in
theorem multiDim (D:MultiData a):specDim (multiSpec D)=
    (∑ i:κ,((D.2 i).val.card-1)) + (D.1.val.card-1) :=by
  classical
  unfold specDim
  change (∑ i:κ,(D.2 i).val.card)-(Fintype.card κ-D.1.val.card+if 2≤D.1.val.card then 1 else 0)=_
  rw [ite_eq_left D.1.property,Finset.sum_tsub_distrib univ (fun i _=> (D.2 i).property.card_pos)]
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ]
  have hsum:Fintype.card κ≤∑ i:κ,(D.2 i).val.card:=by
    simpa using (sum_le_sum (f:=fun _:κ=>1) (g:=fun i:κ=>(D.2 i).val.card) (fun i (_:i∈(univ:Finset κ))=>(D.2 i).property.card_pos))
  have hT:D.1.val.card≤Fintype.card κ:=D.1.val.card_le_univ
  have:=D.1.property
  change (∑ i:κ,(D.2 i).val.card)-(Fintype.card κ-D.1.val.card+1)=(∑ i:κ,(D.2 i).val.card)-Fintype.card κ+(D.1.val.card-1)
  omega

theorem singlePoly (o:κ): (∑ S:∀i:{i:κ // i≠o},NES (Fin (a i)), (X:QPoly)^(specDim (singleSpec ⟨o,S⟩))) =
    ∏ i∈univ.erase o,P (a i) := by
  classical
  simp_rw [singleDim,←prod_pow_eq_pow_sum]
  rw [←Fintype.prod_sum (fun (i:{i:κ // i≠o}) (S:NES (Fin (a i)))=>(X:QPoly)^(S.val.card-1))]
  simp_rw [supportPoly,Fintype.card_fin]
  symm
  exact Finset.prod_subtype (univ.erase o) (fun i=>by simp) (fun i=>P (a i))

theorem multiPoly : (∑ D:MultiData a,(X:QPoly)^(specDim (multiSpec D)))=
    (∏ i:κ,P (a i))*Cpoly (Fintype.card κ) :=by
  classical
  rw [Fintype.sum_prod_type]
  simp_rw [multiDim,pow_add,←sum_mul,←prod_pow_eq_pow_sum]
  have hV:(∑ S:∀i:κ,NES (Fin (a i)), ∏ i:κ,(X:QPoly)^((S i).val.card-1))=∏ i:κ,P (a i) :=by
    rw [←Fintype.prod_sum (fun (i:κ) (S:NES (Fin (a i)))=>(X:QPoly)^(S.val.card-1))]
    simp_rw [supportPoly,Fintype.card_fin]
  rw [hV,←mul_sum,multiTPoly]

theorem spec_poly_eq : specPoly a=(∏ i:κ,P (a i))*Cpoly (Fintype.card κ)+
      ∑ o:κ, ∏ i∈univ.erase o,P (a i) := by
  classical
  unfold specPoly
  rw [←specSumEquiv.sum_comp]
  rw [Fintype.sum_sum_type]
  change (∑ x:SingleData a,(X:QPoly)^specDim (singleSpec x))+
    (∑ x:MultiData a,(X:QPoly)^specDim (multiSpec x))=_
  rw [Fintype.sum_sigma,multiPoly]
  simp_rw [singlePoly]
  ring

theorem faceCount_eq {M:Matroid (Ground a)} (hM:IsTruncPartition M) (ha:∀ i,0<a i)
    (hs:0<Fintype.card κ) (k:ℕ) : (FCount M k:ℚ)=(specPoly a).coeff k :=by
  classical
  let e : {d:FaceSpec a // specDim d=k} ≃ {F:Set (Ground a→ℝ) // F.Nonempty ∧ IsExposed ℝ (BasePolytope M) F ∧
    Module.finrank ℝ (affineSpan ℝ F).direction=k} :=
    Equiv.ofBijective (fun d=>⟨FaceOf d.val,⟨point d.val,point_mem_face d.val⟩,
       (Q_eq_basePolytope hM ha hs).symm ▸ face_exposed d.val,by rw [face_dimension];exact d.property⟩) (by
      constructor
      · intro d e he
        apply Subtype.ext
        exact faceOf_injective (congrArg Subtype.val he)
      · rintro ⟨F,hN,hE,hD⟩
        have hEQ:IsExposed ℝ (Q a) F:=(Q_eq_basePolytope hM ha hs) ▸ hE
        obtain ⟨d,hd⟩:=faceEquiv.surjective ⟨F,hN,hEQ⟩
        have hface:FaceOf d=F:=congrArg Subtype.val hd
        have hk:specDim d=k:=by unfold specDim; rw [←face_dimension,hface,hD]
        exact ⟨⟨d,hk⟩,Subtype.ext hface⟩)
  unfold FCount
  rw [←Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype]
  unfold specPoly
  change _ = (Polynomial.lcoeff ℚ k) _
  rw [map_sum]
  simp_rw [Polynomial.lcoeff_apply,Polynomial.coeff_X_pow]
  rw [←sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  congr 1
  congr 1
  apply filter_congr
  intro d _
  exact eq_comm

end FSPrefix
