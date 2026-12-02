module
public import Bijection
public import Poly
@[expose] public section
open Finset Polynomial
namespace FSPrefix
variable {κ:Type} [Fintype κ] [DecidableEq κ] {a:κ→ℕ}

abbrev NES (α:Type) [Fintype α] := {S:Finset α // S.Nonempty}
abbrev SingleData (a:κ→ℕ) := Σ o:κ,∀ i:{i:κ // i≠o},NES (Fin (a i))
abbrev MultiData (a:κ→ℕ) := {T:Finset κ // 2≤T.card} × (∀ i:κ,NES (Fin (a i)))

noncomputable def singleSpec (D:SingleData a):FaceSpec a :=
  ⟨{D.1},fun i=>if h:i≠D.1 then (D.2 ⟨i,h⟩).val else ∅,singleton_nonempty _,by
    intro i
    split_ifs with h
    · simp [(D.2 ⟨i,h⟩).property,Ne.symm h]
    · have he:i=D.1:=by simpa using h
      simp [he]⟩

def multiSpec (D:MultiData a):FaceSpec a :=
  ⟨D.1.val,fun i=>(D.2 i).val,card_pos.mp (by have:=D.1.property;omega),by
    intro i
    have h:D.1.val≠{i}:=fun h=>by have:=D.1.property; rw [h,card_singleton] at this;omega
    simp [(D.2 i).property,h]⟩

omit [Fintype κ] [DecidableEq κ] in
theorem multi_support (d:FaceSpec a) (h:2≤d.T.card) (i:κ): (d.S i).Nonempty :=
  (d.support_nonempty i).mpr (fun he=>by rw [he,card_singleton] at h;omega)

noncomputable def fromSingle (d:FaceSpec a) (o:κ) (h:d.T={o}):SingleData a :=
  ⟨o,fun i=>⟨d.S i,(d.support_nonempty i).mpr
    (fun he=>i.property (singleton_inj.mp (he.symm.trans h)))⟩⟩

omit [Fintype κ] in
theorem fromSingle_singleSpec (D:SingleData a) (o:κ) (h:(singleSpec D).T={o}):
    fromSingle (singleSpec D) o h=D := by
  have he:o=D.1 := (singleton_inj.mp h).symm
  subst o
  rcases D with ⟨o,S⟩
  unfold fromSingle singleSpec
  congr 1
  funext i
  apply Subtype.ext
  simp only [dite_eq_left i.property]

noncomputable def specSumEquiv : (SingleData a ⊕ MultiData a) ≃ FaceSpec a where
  toFun := Sum.elim singleSpec multiSpec
  invFun d := if h:2≤d.T.card then
    Sum.inr (⟨d.T,h⟩,fun i=>⟨d.S i,multi_support d h i⟩)
    else
      let ho:∃ o,d.T={o}:=card_eq_one.mp (by have:=d.nonempty.card_pos;omega)
      Sum.inl (fromSingle d (Classical.choose ho) (Classical.choose_spec ho))
  left_inv := by
    intro D
    cases D with
    | inl D =>
      dsimp only [Sum.elim_inl]
      have h:¬2≤(singleSpec D).T.card:=by change ¬2≤({D.1}:Finset κ).card; simp
      rw [dite_eq_right h]
      change Sum.inl (fromSingle (singleSpec D) _ _) = Sum.inl D
      rw [fromSingle_singleSpec]
    | inr D =>
      dsimp only [Sum.elim_inr]
      have h:2≤(multiSpec D).T.card:=D.1.property
      rw [dite_eq_left h]
      rfl
  right_inv := by
    intro d
    dsimp
    split_ifs with h
    · cases d; rfl
    · generalize_proofs ho
      have he:=Classical.choose_spec ho
      change singleSpec (fromSingle d _ he)=d
      unfold singleSpec fromSingle
      congr 1
      · exact he.symm
      · funext i
        split_ifs with hi
        · rfl
        · have hi':i=Classical.choose ho:=by simpa using hi
          subst i
          exact (not_nonempty_iff_eq_empty.mp (fun hN=>(d.support_nonempty _).mp hN he)).symm

noncomputable instance faceSpecFintype : Fintype (FaceSpec a) :=
  Fintype.ofEquiv (SingleData a ⊕ MultiData a) specSumEquiv

noncomputable def specDim (d:FaceSpec a) :ℕ :=
  (∑ i,(d.S i).card) - (Fintype.card κ - d.T.card + if 2≤d.T.card then 1 else 0)

noncomputable def specPoly (a:κ→ℕ) :QPoly :=∑ d:FaceSpec a, X^(specDim d)

theorem supportPoly (α:Type) [Fintype α] : (∑ S:NES α, (X:QPoly)^((S.val.card)-1))=P (Fintype.card α) := by
  classical
  ext k
  rw [P_coeff]
  change (Polynomial.lcoeff ℚ k) _=_
  rw [map_sum]
  simp_rw [Polynomial.lcoeff_apply,Polynomial.coeff_X_pow]
  rw [←sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  have he:Fintype.card {S:NES α // k=S.val.card-1}=(Fintype.card α).choose (k+1) := by
    let e:{S:NES α // k=S.val.card-1} ≃ {S:Finset α // S.card=k+1} :=
      {toFun:=fun S=>⟨S.val.val,by have:=S.val.property.card_pos;have:=S.property;omega⟩
       invFun:=fun S=>⟨⟨S.val,card_pos.mp (by have:=S.property;omega)⟩,by change k=S.val.card-1; have:=S.property;omega⟩
       left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
    rw [Fintype.card_congr e,Fintype.card_finset_len]
  rw [Fintype.card_subtype] at he
  exact_mod_cast he

omit [DecidableEq κ] in
theorem multiTPoly : (∑ T:{T:Finset κ // 2≤T.card}, (X:QPoly)^(T.val.card-1))=Cpoly (Fintype.card κ) := by
  classical
  by_cases hs:0<Fintype.card κ
  · rw [Cpoly_eq _ hs]
    ext k
    change (Polynomial.lcoeff ℚ k) _=_
    rw [map_sum]
    simp_rw [Polynomial.lcoeff_apply,Polynomial.coeff_X_pow]
    rw [←sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    rw [Polynomial.coeff_sub,P_coeff]
    cases k with
    | zero =>
      rw [Polynomial.coeff_C_zero,Nat.choose_one_right,sub_self]
      have hz:(univ.filter (fun T:{T:Finset κ // 2≤T.card}=>0=T.val.card-1))=∅:=by
        ext T; simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
        have:=T.property;omega
      rw [hz,card_empty,Nat.cast_zero]
    | succ k =>
      rw [Polynomial.coeff_C_succ,sub_zero]
      have he:Fintype.card {T:{T:Finset κ // 2≤T.card} // k+1=T.val.card-1}=(Fintype.card κ).choose (k+2) := by
        let e:{T:{T:Finset κ // 2≤T.card} // k+1=T.val.card-1} ≃ {T:Finset κ // T.card=k+2} :=
          {toFun:=fun T=>⟨T.val.val,by have:=T.property;omega⟩
           invFun:=fun T=>⟨⟨T.val,by have:=T.property;omega⟩,by change k+1=T.val.card-1; have:=T.property;omega⟩
           left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
        rw [Fintype.card_congr e,Fintype.card_finset_len]
      rw [Fintype.card_subtype] at he
      exact_mod_cast he
  · have h0:Fintype.card κ=0:=by omega
    rw [h0]
    unfold Cpoly
    simp only [range_zero,sum_empty]
    apply sum_eq_zero
    intro T _
    have hh:=T.val.card_le_univ
    rw [h0] at hh
    have:=T.property; omega

end FSPrefix
