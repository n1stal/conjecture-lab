module
public import SylvesterLengths

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp Finset Matrix Classical
open InterceptData

theorem syl_prob_regular (k:ℕ) (i:Fin (k+1)) :
    (sylvesterData k).prob (lower i.castSucc)=term i.val := by
  rw [(sylvesterData k).prob_lower]
  change (sylD k i.castSucc:ℝ)⁻¹=_
  rw [sylD_regular]
  simp [term,one_div]

theorem syl_prob_last (k:ℕ) :
    (sylvesterData k).prob (lower (Fin.last (k+1)))=(sylM k:ℝ)⁻¹ := by
  rw [(sylvesterData k).prob_lower]
  change (sylD k (Fin.last (k+1)):ℝ)⁻¹=_
  rw [sylD_last]

theorem syl_prob_upper (k:ℕ) :
    (sylvesterData k).prob (sylvesterData k).upper=(sylM k:ℝ)⁻¹ :=
  (sylvesterData k).prob_upper

noncomputable def lowerMass (k:ℕ) : ℝ :=
  ∑ i:Fin (k+2),(sylvesterData k).prob (lower i)

theorem lowerMass_value (k:ℕ) : lowerMass k=1-(sylM k:ℝ)⁻¹ := by
  have hh:∑ u∈(sylvesterData k).normals,(sylvesterData k).prob u=1:=(sylvesterData k).prob_sum
  rw [(sylvesterData k).sum_normals,syl_prob_upper] at hh
  unfold lowerMass
  linarith

theorem lower_square_sum (k:ℕ) :
    (∑ i:Fin (k+2),((sylvesterData k).prob (lower i))^2)=
      pref (fun i=>(term i)^2) (k+1)+((sylM k:ℝ)⁻¹)^2 := by
  rw [Fin.sum_univ_castSucc,syl_prob_last]
  simp_rw [syl_prob_regular]
  unfold pref
  exact congrArg (fun x : ℝ => x + ((sylM k:ℝ)⁻¹)^2) (Fin.sum_univ_eq_sum_range (fun i => term i ^ 2) (k+1))

theorem upper_lower_weighted_sum (k:ℕ) :
    (∑ i:Fin (k+2),(sylvesterData k).prob (sylvesterData k).upper*
      (sylvesterData k).prob (lower i)*
      (DouaiSharp.latticeLength (sylvesterData k).upper (lower i):ℝ)^2)=
      (sylM k:ℝ)⁻¹*lowerMass k+3*((sylM k:ℝ)⁻¹)^2 := by
  rw [Fin.sum_univ_castSucc]
  simp_rw [upper_lower_length_regular,upper_lower_length_last, Nat.cast_one,Nat.cast_ofNat,
    one_pow,mul_one,syl_prob_upper,syl_prob_last]
  unfold lowerMass
  rw [show (∑ i:Fin (k+2),(sylvesterData k).prob (lower i)) = (∑ i:Fin (k+1),(sylvesterData k).prob (lower i.castSucc))+(sylvesterData k).prob (lower (Fin.last (k+1))) from Fin.sum_univ_castSucc _ ,syl_prob_last,mul_add,mul_sum]
  ring

theorem lower_lower_weighted_sum (k:ℕ) :
    (∑ i:Fin (k+2),∑ j:Fin (k+2),if lower i=lower j then (0:ℝ) else
      (sylvesterData k).prob (lower i)*(sylvesterData k).prob (lower j)*
        (DouaiSharp.latticeLength (lower i) (lower j):ℝ)^2)=
      (lowerMass k)^2-∑ i:Fin (k+2),((sylvesterData k).prob (lower i))^2 := by
  have h:∀ i j:Fin (k+2),(if lower i=lower j then (0:ℝ) else
      (sylvesterData k).prob (lower i)*(sylvesterData k).prob (lower j)*
        (DouaiSharp.latticeLength (lower i) (lower j):ℝ)^2)=
      (sylvesterData k).prob (lower i)*(sylvesterData k).prob (lower j)-
        if i=j then ((sylvesterData k).prob (lower i))^2 else 0 := by
    intro i j
    by_cases he:i=j
    · subst j
      simp [pow_two]
    · have hn:lower i≠lower j:=fun he'=>he (lower_inj he')
      rw [ite_eq_right hn,ite_eq_right he,lower_length_one he]
      norm_num
  simp_rw [h,sum_sub_distrib]
  have hdiag:(∑ i:Fin (k+2),∑ j:Fin (k+2),if i=j then ((sylvesterData k).prob (lower i))^2 else 0)=
      ∑ i:Fin (k+2),((sylvesterData k).prob (lower i))^2 := by
    apply sum_congr rfl
    intro i _
    simp
  rw [hdiag]
  have hmain:(∑ i:Fin (k+2),∑ j:Fin (k+2),(sylvesterData k).prob (lower i)*(sylvesterData k).prob (lower j))=
      (lowerMass k)^2 := by
    unfold lowerMass
    rw [pow_two,sum_mul]
    exact sum_congr rfl (fun i _=>(mul_sum _ _ _).symm)
  rw [hmain]

/-- Exact measured rank-one correction for the actual Sylvester
intercept family. No asymptotic enumeration of h* vectors is needed. -/
theorem sylvester_weighted_pairs (k:ℕ) :
    (∑ u∈(sylvesterData k).normals,∑ z∈(sylvesterData k).normals,
      if u=z then 0 else (sylvesterData k).prob u*(sylvesterData k).prob z*
        (DouaiSharp.latticeLength u z:ℝ)^2)=
    1-pref (fun i=>(term i)^2) (k+1)+((den (k+1):ℝ)⁻¹)^2 := by
  let S:=sylvesterData k
  change (∑ u∈S.normals,∑ z∈S.normals,if u=z then 0 else S.prob u*S.prob z*(DouaiSharp.latticeLength u z:ℝ)^2)=_
  simp_rw [S.sum_normals]
  have hUpper:∀ i:Fin (k+2),S.upper≠lower i:=S.upper_ne_lower
  have hsym:∀ i:Fin (k+2),(S.prob (lower i)*S.prob S.upper*
       (DouaiSharp.latticeLength (lower i) S.upper:ℝ)^2)=
      S.prob S.upper*S.prob (lower i)*(DouaiSharp.latticeLength S.upper (lower i):ℝ)^2 := by
    intro i
    rw [latticeLength_symm_fin (lower i) S.upper]
    ring
  simp only [ite_true,zero_add]
  simp_rw [ite_eq_right (hUpper _),ite_eq_right (Ne.symm (hUpper _)),hsym,sum_add_distrib]
  have hU:=upper_lower_weighted_sum k
  have hLL:=lower_lower_weighted_sum k
  change (∑ i:Fin (k+2),S.prob S.upper*S.prob (lower i)*
     (DouaiSharp.latticeLength S.upper (lower i):ℝ)^2)+
    ((∑ i:Fin (k+2),S.prob S.upper*S.prob (lower i)*(DouaiSharp.latticeLength S.upper (lower i):ℝ)^2)+
      ∑ i:Fin (k+2),∑ j:Fin (k+2),if lower i=lower j then 0 else S.prob (lower i)*S.prob (lower j)*
      (DouaiSharp.latticeLength (lower i) (lower j):ℝ)^2)=_
  dsimp [S]
  rw [hU,hLL,lowerMass_value,lower_square_sum]
  unfold sylM
  push_cast
  have hk:0<(den (k+1):ℝ):=by exact_mod_cast den_pos (k+1)
  field_simp
  ring

#print axioms sylvester_weighted_pairs
end DouaiBarycentric

