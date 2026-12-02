module
public import OscCoeff
public import OscStatement
@[expose] public section
namespace Oscillation
open scoped BigOperators

noncomputable def A (r:ℕ) := divisorSum evenMu r
noncomputable def B (r:ℕ) := divisorSum oddMu r

theorem mu_empty : mu ([]:Perm)=0 := by
  have h:=mu_sum ([]:Perm)
  simpa [downset,downAux,base] using h

theorem mu_one : mu ([0]:Perm)=1 := by
  have h:=mu_sum ([0]:Perm)
  rw [show downset ([0]:Perm) = {[],[0]} by decide] at h
  simpa [base,mu_empty] using h

theorem mu_two (p:ℕ) (hp:p<2) : mu (piece 2 p)=-1 := by
  have he:piece 2 p=[1,0] := by
    rw [piece_small_phase (by omega) hp]
    decide
  rw [he]
  have h:=mu_sum ([1,0]:Perm)
  rw [show downset ([1,0]:Perm) = {[],[0],[1,0]} by decide] at h
  norm_num [base,mu_empty,mu_one] at h
  omega

theorem mu_inc_two : mu ([0,1]:Perm)=-1 := by
  have h:=mu_sum ([0,1]:Perm)
  rw [show downset ([0,1]:Perm) = {[],[0],[0,1]} by decide] at h
  norm_num [base,mu_empty,mu_one] at h
  omega

theorem mu_three : mu (piece 3 0)=1 := by
  rw [show piece 3 0 = [2,0,1] by decide]
  have h:=mu_sum ([2,0,1]:Perm)
  rw [show downset ([2,0,1]:Perm) = {[],[0],[0,1],[1,0],[2,0,1]} by decide] at h
  have h21 : mu ([1,0]:Perm)=-1 := by simpa [show piece 2 0=[1,0] by decide] using mu_two 0 (by decide)
  norm_num [base,mu_empty,mu_one,mu_inc_two,h21] at h
  omega

theorem edge_value : atomValue edge=-1 := by
  unfold atomValue
  change mu (piece 2 0 ++ [])=-1
  simpa using mu_two 0 (by decide)

theorem even_value (a p:ℕ) (ha:3≤a) (hp:p<2) : atomValue (evenBlock a p)=-evenMu a := by
  unfold atomValue evenMu
  rw [ite_eq_left ha,neg_neg]
  change mu (piece (2*a-2) p ++ [])=_
  rw [List.append_nil]
  have hh:p=0∨p=1:=by omega
  rcases hh with rfl|rfl
  · rfl
  · exact mu_phase _

theorem odd_value (a p:ℕ) (ha:2≤a) (hp:p<2) : atomValue (oddBlock a p)=oddMu a := by
  unfold atomValue oddMu
  rw [ite_eq_left ha]
  change mu (piece (2*a-1) p ++ [])=_
  rw [List.append_nil]
  have hh:p=0∨p=1:=by omega
  rcases hh with rfl|rfl
  · rfl
  · exact mu_phase _

theorem host_valid (N:ℕ) (hN:0<N) : (host N).Valid := by
  unfold host Block.Valid
  simp
  exact hN

theorem indecomp_zeta (N:ℕ) (hN:3≤N) :
    ∑ b∈blocks N, atomValue b*coeff N b = 0 := by
  let w:List Block:=[host N]
  have hw:∀ b∈w,b.Valid:=by intro b hb; simp [w] at hb; subst b; exact host_valid N (by omega)
  have hR:sizeSum w≤N:=by simp [w,sizeSum,host]
  have hn:w≠[]:=by simp [w]
  have hEq : ∑ q∈downset (decode w),candidate (blocks N) N atomValue q =
      ∑ q∈downset (decode w),mu q := by
    apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨v,hv,he⟩:=occurs_decode_word hw (mem_downset.mp hq)
    have hsize: sizeSum v≤N:=(wordOccurs_size hv).1.trans hR
    rw [←he]
    exact candidate_actual _ _ (blocks_valid _) (blocks_cover _) _ hsize (wordOccurs_valid hw hv)
  have hz:=candidate_capacity (blocks N) N atomValue w (fun b hb=>(blocks_valid N b hb).1) hw hn hR
  rw [hEq,mu_sum] at hz
  have hbase:base (decode w)=0:=by
    unfold base
    rw [decode_length]
    simp [w,sizeSum,host,show N≠1 by omega]
  have hs:=singleton_occurs hw hn
  have hss : WordOccurs [singleton,singleton] w := by
    have hcan:=canonical_of_block (host_valid N (by omega)) (by change 0<2; decide) (Or.inr rfl)
    change canonical N 0=[host N] at hcan
    change WordOccurs [singleton,singleton] [host N]
    rw [←hcan]
    apply (exact_packing (by decide : 0<2) (by simp [singleton_valid])).mpr
    refine ⟨0,by omega,by change 1≤N; omega,Or.inl (by decide),?_⟩
    exact ⟨2,by decide,by change 3≤N; exact hN,Or.inl (by decide),trivial⟩
  rw [hbase] at hz
  simp only [occInd,ind_true hs,ind_true hss,sub_self,zero_add] at hz
  have he : ∑ b∈blocks N, atomValue b*coeff N b = 0 := by
    change (∑ b∈blocks N, atomValue b*((hostCap b false false w:ℤ)-hostCap b true false w-hostCap b false true w+hostCap b true true w))=0
    exact hz.symm
  exact he

theorem divisor_extend (f:ℕ→ℤ) (R m c:ℕ) (hm:0<m) (hR:m≤R)
    (hz:∀ a,a<c→f a=0) :
    (∑ a∈(Finset.range (R+1)).filter (fun a=>c≤a), indD a m*f a)=divisorSum f m := by
  classical
  have h1 : (∑ a∈(Finset.range (R+1)).filter (fun a=>c≤a), indD a m*f a) =
      ∑ a∈Finset.range (R+1),indD a m*f a := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a _ ha
    have hlt:a<c:=by by_contra hh; apply ha; exact Finset.mem_filter.mpr ⟨by assumption,by omega⟩
    rw [hz a hlt,mul_zero]
  rw [h1,divisorSum_indicator]
  symm
  apply Finset.sum_subset
  · intro a ha
    have hh:=Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    exact Finset.mem_range.mpr (by omega)
  · intro a ha hne
    have hnd:¬a∣m := by
      intro hd
      have hap:0<a := Nat.pos_of_dvd_of_pos hd hm
      have hale :=Nat.le_of_dvd hm hd
      exact hne (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hap⟩)
    simp [indD,hnd]

theorem e_sum_extend (R m:ℕ) (hm:0<m) (hR:m≤R) :
    ∑ a∈eIndices R, indD a m*evenMu a = A m := by
  unfold eIndices A
  exact divisor_extend evenMu R m 3 hm hR (fun a ha=>by simp [evenMu,show ¬3≤a by omega])

theorem o_sum_extend (R m:ℕ) (hm:0<m) (hR:m≤R) :
    ∑ a∈oIndices R, indD a m*oddMu a = B m := by
  unfold oIndices B
  exact divisor_extend oddMu R m 2 hm hR (fun a ha=>by simp [oddMu,show ¬2≤a by omega])

theorem actual_even_recurrence (m:ℕ) (hm:2≤m) :
    A (m+1)=A (m-1)+2*(B m-B (m-1))-c2 (2*m) := by
  have hz:=indecomp_zeta (2*m) (by omega)
  rw [sum_blocks] at hz
  rw [edge_value,edge_coeff _ (by omega)] at hz
  have he : (∑ a∈eIndices (2*m),
      (atomValue (evenBlock a 0)*coeff (2*m) (evenBlock a 0)+
        atomValue (evenBlock a 1)*coeff (2*m) (evenBlock a 1))) =
      -(A (m+1)-A (m-1)) := by
    calc
      _ = ∑ a∈eIndices (2*m), -(indD a (m+1)*evenMu a-indD a (m-1)*evenMu a) := by
        apply Finset.sum_congr rfl
        intro a ha
        have ha' := (Finset.mem_filter.mp ha).2
        rw [even_value _ _ ha' (by decide),even_value _ _ ha' (by decide)]
        have hc:=coeff_even_even m a hm ha'
        rw [←mul_add,hc]
        ring
      _ = _ := by
        rw [Finset.sum_neg_distrib,Finset.sum_sub_distrib,e_sum_extend _ _ (by omega) (by omega),
          e_sum_extend _ _ (by omega) (by omega)]
  have ho : (∑ a∈oIndices (2*m),
      (atomValue (oddBlock a 0)*coeff (2*m) (oddBlock a 0)+
        atomValue (oddBlock a 1)*coeff (2*m) (oddBlock a 1))) =
      2*(B m-B (m-1)) := by
    calc
      _ = ∑ a∈oIndices (2*m), 2*(indD a m*oddMu a-indD a (m-1)*oddMu a) := by
        apply Finset.sum_congr rfl
        intro a ha
        have ha' := (Finset.mem_filter.mp ha).2
        rw [odd_value _ _ ha' (by decide),odd_value _ _ ha' (by decide),←mul_add,coeff_odd_even m a hm ha']
        ring
      _ = _ := by
        rw [←Finset.mul_sum,Finset.sum_sub_distrib,o_sum_extend _ _ (by omega) (by omega),
          o_sum_extend _ _ (by omega) (by omega)]
  rw [he,ho] at hz
  omega

theorem actual_odd_recurrence (m:ℕ) (hm:2≤m) :
    B (m+1)=B (m-1)+2*(A (m+1)-A m)+c2 (2*m+1) := by
  have hz:=indecomp_zeta (2*m+1) (by omega)
  rw [sum_blocks] at hz
  rw [edge_value,edge_coeff _ (by omega)] at hz
  have he : (∑ a∈eIndices (2*m+1),
      (atomValue (evenBlock a 0)*coeff (2*m+1) (evenBlock a 0)+
        atomValue (evenBlock a 1)*coeff (2*m+1) (evenBlock a 1))) =
      -2*(A (m+1)-A m) := by
    calc
      _ = ∑ a∈eIndices (2*m+1), -2*(indD a (m+1)*evenMu a-indD a m*evenMu a) := by
        apply Finset.sum_congr rfl
        intro a ha
        have ha' := (Finset.mem_filter.mp ha).2
        rw [even_value _ _ ha' (by decide),even_value _ _ ha' (by decide),←mul_add,coeff_even_odd m a hm ha']
        ring
      _ = _ := by
        rw [←Finset.mul_sum,Finset.sum_sub_distrib,e_sum_extend _ _ (by omega) (by omega),
          e_sum_extend _ _ (by omega) (by omega)]
  have ho : (∑ a∈oIndices (2*m+1),
      (atomValue (oddBlock a 0)*coeff (2*m+1) (oddBlock a 0)+
        atomValue (oddBlock a 1)*coeff (2*m+1) (oddBlock a 1))) =
      B (m+1)-B (m-1) := by
    calc
      _ = ∑ a∈oIndices (2*m+1), (indD a (m+1)*oddMu a-indD a (m-1)*oddMu a) := by
        apply Finset.sum_congr rfl
        intro a ha
        have ha' := (Finset.mem_filter.mp ha).2
        rw [odd_value _ _ ha' (by decide),odd_value _ _ ha' (by decide),←mul_add,coeff_odd_odd m a hm ha']
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib,o_sum_extend _ _ (by omega) (by omega),
          o_sum_extend _ _ (by omega) (by omega)]
  rw [he,ho] at hz
  omega

theorem actual_exact_sums : ∀ r, 1≤r → A r=evenSum r ∧ B r=oddSum r := by
  have h1: (Finset.range 2).filter (fun s=>0<s ∧ s∣1)={1} := by decide
  have h2: (Finset.range 3).filter (fun s=>0<s ∧ s∣2)={1,2} := by decide
  apply recurrence_unique A B
  · unfold A divisorSum; rw [h1]; norm_num [evenMu]
  · unfold A divisorSum; rw [h2]; norm_num [evenMu]
  · unfold B divisorSum; rw [h1]; norm_num [oddMu]
  · unfold B divisorSum; rw [h2]; norm_num [oddMu,mu_three]
  · exact actual_even_recurrence
  · exact actual_odd_recurrence

#print axioms actual_exact_sums
end Oscillation
